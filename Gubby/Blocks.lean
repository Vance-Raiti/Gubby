import Gubby.Obligations
/-!
Gubby's syntax: the binders of expressions, and the blocks (U3). Each outermost block is one Lean command, which is
accepted or rejected as a whole.
-/
open Lean Meta Elab Command Term

namespace Gubby

/-! ## Syntax -/

/-- A variable `x`, or a family `X..k` with the members `X_1, …, X_k`. -/
syntax gubbyVar := ident (".." noWs ident)?
/-- Variables with their noun, as in `T U : type`. -/
syntax gubbyGroup := gubbyVar+ " : " term
syntax gubbyIntro := "for " gubbyGroup,+ " => "
syntax phrasingNo := "⟪" num "⟫"

syntax (name := forEveryStx) "forEvery " gubbyVar " : " term ", " term : term
syntax (name := forSomeStx) "forSome " gubbyVar " : " term ", " term : term

/-- A name, with its plural if it is not regular. -/
syntax gubbyName := str (" / " str)?
/-- A further term wording, given in apposition. -/
syntax gubbyAlias := " alias " ident gubbyName
/-- A definiendum: a term form and a name, the arguments, and a notation. -/
syntax gubbyHead := ident (gubbyName)? (ppSpace colGt ident)* (" written " str)? gubbyAlias*
syntax gubbyClause := ppLine "| " (gubbyIntro)? term (" if " term)?
syntax gubbyValue := " := " (phrasingNo)? term
/-- The groups after `on` are the arguments that the clauses determine. -/
syntax gubbyClauses := " clauses" (" on " gubbyGroup,+)? gubbyClause+
syntax gubbyDefine := ppLine "define " ident (ppSpace gubbyIntro)? ppSpace gubbyHead (gubbyValue <|> gubbyClauses)
syntax gubbyAssume := ppLine "assume " ident " : " term
syntax gubbyAlso := ppLine "also " term
syntax gubbyBy := ppLine "by " Lean.Parser.Tactic.tacticSeq

declare_syntax_cat gubbyStep
syntax gubbyProof := (ppLine "proof" gubbyStep* ppLine "qed" (gubbyBy)?) <|> gubbyBy
syntax "let " gubbyGroup : gubbyStep
syntax "suppose " ident " : " term : gubbyStep
syntax "have " ident " : " term (gubbyBy)? : gubbyStep
syntax "claim " ident " : " term (gubbyProof)? : gubbyStep

declare_syntax_cat gubbyPrimitive
syntax gubbyCtor := " | " ident bracketedBinder*
/-- A fundamental type, and the noun for its objects. With constructors, its objects are generated freely. -/
syntax "object " ident " : " ident gubbyName gubbyCtor* : gubbyPrimitive
/-- A noun for the objects of a type that Lean already has. -/
syntax "object " "(" term ")" " : " ident gubbyName : gubbyPrimitive
/-- A primitive predicate. After `:=` is its mechanization, if Lean has one. -/
syntax "predicate " ident (ppSpace gubbyIntro)? ppSpace gubbyHead (" := " ident)? : gubbyPrimitive
/-- A function, and the noun for its values. It is primitive, or, after `:=`, a constructor of a type. -/
syntax "function " ident (ppSpace gubbyIntro)? ppSpace gubbyHead " : " term (" := " ident)? : gubbyPrimitive
syntax "fact " ident " : " term : gubbyPrimitive

declare_syntax_cat gubbyBlock
syntax gubbySays := ppLine "says " term
/-- A definition block (U6). The proof is for the obligations that the automation leaves. -/
syntax "definition " ident gubbyAssume* gubbyDefine+ gubbyAlso* (gubbyBy)? : gubbyBlock
syntax resultKind := "theorem" <|> "proposition" <|> "lemma" <|> "corollary"
/-- A result, with its proof. `inferring` declares it a rule of inference (S7). -/
syntax "result " ("inferring ")? resultKind ident (str)? gubbyAssume* ppLine "states " term (gubbyProof)? : gubbyBlock
syntax "remark " ident gubbyAssume* gubbySays+ (gubbyBy)? : gubbyBlock
syntax "illustration " ident gubbyAssume* gubbySays+ (gubbyBy)? : gubbyBlock
/-- A system (S9). Its facts are axioms. -/
syntax "system " ident (ppLine colGe (gubbyPrimitive <|> gubbyBlock))+ ppLine "endsystem" : gubbyBlock

syntax (name := blockCmd) gubbyBlock : command

/-- The order in which blocks are shown. -/
syntax (name := displayCmd) "display " str " where " ident,+ : command

/-! ## Variables -/

structure Var where
  fvar : Expr
  /-- As written in the source. -/
  name : Name
  /-- For a family, `X..k`. -/
  shown : Name
  noun : Expr
  deriving Inhabited

def parseVar : TSyntax ``gubbyVar → TermElabM (Name × Name)
  | `(gubbyVar| $x:ident) => return (x.getId, x.getId)
  | `(gubbyVar| $x:ident..$k:ident) => return (x.getId, .mkSimple s!"{x.getId}..{k.getId}")
  | _ => throwUnsupportedSyntax

/-- A noun, and the type of the objects that it applies to. -/
def elabNoun (t : Term) : TermElabM (Expr × Expr) := do
  let α ← mkFreshTypeMVar
  let e ← elabTermEnsuringType t (← mkArrow α (mkSort .zero))
  synthesizeSyntheticMVarsNoPostponing
  return (← instantiateMVars e, ← instantiateMVars α)

def Var.prop (v : Var) : MetaM Expr := do
  if v.name == v.shown then return v.noun.beta #[v.fvar]
  let α := (← whnfR (← inferType v.fvar)).appArg!
  withLocalDeclD `x α fun x => do
    let mem ← mkAppM ``Membership.mem #[v.fvar, x]
    mkForallFVars #[x] (← mkArrow mem (v.noun.beta #[x]))

partial def withVar {α : Type} (v : TSyntax ``gubbyVar) (noun ty : Expr) (k : Var → TermElabM α) : TermElabM α := do
  let (name, shown) ← parseVar v
  let ty ← if name == shown then pure ty else mkAppM ``List #[ty]
  withLocalDeclD name ty fun x => k { fvar := x, name, shown, noun }

/-- Binds a variable or a family with the kind `one` or `many`. -/
def elabBinder (one : Name) (many? : Option Name) (v : TSyntax ``gubbyVar) (n b : Term) : TermElabM Expr := do
  let (noun, ty) ← elabNoun n
  withVar v noun ty fun x => do
    let body ← elabTermEnsuringType b (mkSort .zero)
    synthesizeSyntheticMVarsNoPostponing
    let .lam _ t b bi ← mkLambdaFVars #[x.fvar] (← instantiateMVars body) | unreachable!
    let isFam := x.name != x.shown
    let some c := if isFam then many? else some one | throwError "a family cannot be used here"
    mkAppM c #[noun, .lam x.shown t b bi]

@[term_elab forEveryStx] def elabForEvery : TermElab := fun stx _ => do
  match stx with
  | `(forEvery $v:gubbyVar : $n, $b) => elabBinder ``Text.every (some ``Text.everyFamily) v n b
  | _ => throwUnsupportedSyntax

@[term_elab forSomeStx] def elabForSome : TermElab := fun stx _ => do
  match stx with
  | `(forSome $v:gubbyVar : $n, $b) => elabBinder ``Text.exist none v n b
  | _ => throwUnsupportedSyntax

/-! ## The state of a block -/

structure BlockState where
  name : Name
  tex : String := ""
  /-- Assumptions, as local hypotheses. -/
  assumptions : Array (Name × Expr × String) := #[]
  obligations : Array Expr := #[]
  /-- Constants that the block declares. -/
  decls : Array Name := #[]
  /-- Expressions, for the blocks that they use. -/
  exprs : Array Expr := #[]
  /-- Functions defined by clauses, with the obligation that their values are unique. -/
  functions : Array (Name × Expr) := #[]
  defining : List Name := []

abbrev BlockM := StateRefT BlockState TermElabM

instance {α : Type} : Inhabited (BlockM α) := ⟨throwError "failed"⟩

def render {α : Type} (x : RenderM α) : BlockM α := do
  let s ← get
  x.run { defining := s.defining }

def emit (s : String) : BlockM Unit := modify fun b => { b with tex := b.tex ++ s ++ "\n" }

/-- A statement of the kind `k`, with its phrasing `n`. -/
def statement (k : Name) (n : Nat) (slots : List (String × String)) : BlockM String := do
  let p ← match statementPhrasing k n with | .ok p => pure p | .error e => throwError e
  let s ← fill p fun slot _ => match slots.lookup slot with
    | some t => return t
    | none => throwError "the phrasing {n} of '{k}' has an unknown slot '{slot}'"
  return (capitalizeTeX s).replace "\\end{gubbyitems}." "\\end{gubbyitems}"
where
  capitalizeTeX (s : String) : String :=
    -- a sentence may start with a link or bold text
    if s.startsWith "\\gubbylink{" || s.startsWith "\\textbf{" then
      match s.splitOn "}{" with
      | a :: b :: r => if s.startsWith "\\gubbylink{" then "}{".intercalate (a :: capitalize b :: r) else bold s
      | _ => bold s
    else capitalize s
  bold (s : String) : String :=
    if s.startsWith "\\textbf{" then "\\textbf{" ++ capitalize (s.drop 8).toString else s

/-- Adds the obligations of `e`, in the scope of `scope`. -/
def oblige (scope : Array Expr) (e : Expr) (isClaim : Bool := false) : BlockM Unit := do
  let s ← get
  let ref ← IO.mkRef s.obligations
  let e' ← raw e
  collect { scope } ref e'
  if isClaim then
    let o ← mkForallFVars scope e'
    ref.modify (·.push o)
  let os ← ref.get
  modify fun b => { b with obligations := os, exprs := b.exprs.push e }

def elabProp (t : Term) : TermElabM Expr := do
  let e ← elabTermEnsuringType t (mkSort .zero)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasExprMVar then throwErrorAt t "this expression has parts that Lean cannot determine:{indentExpr e}"
  return e

/-! ### Introductions -/

def introTeX (groups : Array (Array Var)) : BlockM String := do
  if groups.isEmpty then return ""
  let ps ← groups.toList.mapM fun g => do
    let v := g[0]!
    let shown := Name.mkSimple ("&".intercalate (g.toList.map (·.shown.toString (escape := false))))
    if g.size == 1 && v.name == v.shown then return article (← render (noun v.noun .sg (some v.shown)))
    render (noun v.noun .pl (some shown))
  return s!"for {joinAnd ps}, "

/-- Introduces groups of variables. `k` gets them, and their variables and hypotheses, in order. -/
partial def withGroups {α : Type} (gs : List (TSyntax ``gubbyGroup)) (k : Array (Array Var) → Array Expr → BlockM α)
    (outer : Array Expr := #[]) (vars : Array (Array Var) := #[]) (scope : Array Expr := #[]) : BlockM α := do
  match gs with
  | [] => k vars scope
  | g :: gs =>
    let `(gubbyGroup| $vs:gubbyVar* : $n:term) := g | throwUnsupportedSyntax
    let (noun, ty) ← elabNoun n
    oblige (outer ++ scope) noun
    goVars vs.toList noun ty #[] scope fun g scope => withGroups gs k outer (vars.push g) scope
where
  goVars (vs : List (TSyntax ``gubbyVar)) (noun ty : Expr) (g : Array Var) (scope : Array Expr)
      (k : Array Var → Array Expr → BlockM α) : BlockM α := do
    match vs with
    | [] => k g scope
    | v :: vs =>
      controlAt TermElabM fun run => withVar v noun ty fun x => do
        withLocalDeclD (x.name.appendAfter "_is") (← raw (← x.prop)) fun h => run do
          goVars vs noun ty (g.push x) (scope.push x.fvar |>.push h) k

def introGroups (i? : Option (TSyntax ``gubbyIntro)) : List (TSyntax ``gubbyGroup) :=
  match i? with
  | some i => match i with
    | `(gubbyIntro| for $gs:gubbyGroup,* =>) => gs.getElems.toList
    | _ => []
  | none => []

/-- Families are shown by the name that also gives their length, while they are rendered. -/
def withShown {α : Type} (vars : Array (Array Var)) (k : BlockM α) : BlockM α := do
  let lctx := vars.flatten.foldl (fun l v => l.setUserName v.fvar.fvarId! v.shown) (← getLCtx)
  let insts ← getLocalInstances
  controlAt TermElabM fun run => withLCtx lctx insts (run k)

/-! ### Accepting a block -/

/-- Axioms that Lean itself gives. -/
def leanAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound, `Lean.ofReduceBool, `Lean.trustCompiler]

/-- The axioms that system blocks give. -/
initialize systemAxiomExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := fun as => as.foldl (fun s a => a.foldl NameSet.insert s) {} }

def checkAxioms (decls : Array Name) : CoreM Unit := do
  for d in decls do
    for a in ← collectAxioms d do
      if a == ``sorryAx then throwError "'{d}' depends on 'sorry'"
      unless leanAxioms.contains a || (systemAxiomExt.getState (← getEnv)).contains a do
        throwError "'{d}' depends on the axiom '{a}', which comes neither from Lean nor from a system block"

def addDef (name : Name) (value : Expr) : BlockM Unit := do
  if (← getEnv).contains name then throwError "there is already an object '{name}'"
  let value ← instantiateMVars value
  if value.hasFVar then throwError "the definition of '{name}' uses a variable that is not among its arguments:{indentExpr value}"
  let type ← instantiateMVars (← inferType value)
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  enableRealizationsForConst name
  modify fun b => { b with decls := b.decls.push name }

def addTheorem (name : Name) (hyps : Array Expr) (type pf : Expr) : BlockM Unit := do
  let type ← instantiateMVars (← mkForallFVars hyps type)
  let value ← instantiateMVars (← mkLambdaFVars hyps pf)
  if value.hasExprMVar then throwError "the proof of '{name}' is incomplete"
  addDecl (.thmDecl { name, levelParams := [], type, value })
  modify fun b => { b with decls := b.decls.push name }

/-- Tries the fixed automation on a goal. -/
def tryAuto (goal : Expr) : TermElabM (Option Expr) := do
  let s ← saveState
  try
    let e ← withoutErrToSorry <| elabTermEnsuringType (← `(by gubby_auto)) goal
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar || e.hasSorry then s.restore; return none
    return some e
  catch _ => s.restore; return none

def proveBy (goal : Expr) (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TermElabM Expr := do
  let e ← withoutErrToSorry <| elabTermEnsuringType (← `(by $tac)) goal
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- Discharges every obligation: with the automation, and then with the source's proof. -/
def discharge (hyps : Array Expr) (tac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) :
    BlockM (Array (Expr × Expr)) := do
  let mut rest := #[]
  let mut proofs := #[]
  let mut i := 0
  for o in (← get).obligations do
    i := i + 1
    match ← tryAuto o with
    | some p =>
      let n := (← get).name ++ .mkSimple s!"obligation_{i}"
      addTheorem n hyps o p
      proofs := proofs.push (o, mkAppN (mkConst n) hyps)
    | none => rest := rest.push o
  if rest.isEmpty then
    if tac?.isSome then throwError "the automation proves every obligation of this block, so its proof is not needed"
    return proofs
  let goal := rest.pop.foldr mkAnd rest.back!
  match tac? with
  | some tac =>
    let n := (← get).name ++ `obligations
    addTheorem n hyps goal (← proveBy goal tac)
    let mut p := mkAppN (mkConst n) hyps
    for o in rest.pop do
      proofs := proofs.push (o, ← mkAppM ``And.left #[p])
      p ← mkAppM ``And.right #[p]
    return proofs.push (rest.back!, p)
  | none =>
    let list := rest.foldl (fun m o => m ++ indentExpr o) m!""
    throwError "the automation cannot prove {rest.size} obligation(s) of this block. Prove them after 'by', or take them as hypotheses with 'assume':{list}"

/-- Records the block, with the assumptions that it makes. -/
def accept (kind title : String) (hyps : Array Expr) : BlockM Unit := do
  let b ← get
  checkAxioms b.decls
  let env ← getEnv
  let mut uses : Array Name := #[]
  for e in b.exprs do
    for c in (← instantiateMVars e).getUsedConstants do
      if let some s := symbol? env c then
        if s.block != b.name && !uses.contains s.block then uses := uses.push s.block
  for d in b.decls do
    if let some v := (← getConstInfo d).value? (allowOpaque := true) then
      for c in v.getUsedConstants do
        if let some r := (resultExt.getState env).find? c then
          if r != b.name && !uses.contains r then uses := uses.push r
  let mut as := #[]
  for (n, _, tex) in b.assumptions, h in hyps do
    as := as.push { name := b.name ++ n, prop := ← instantiateMVars (← inferType h), tex }
  if (block? env b.name).isSome then throwError "there is already a block '{b.name}'"
  modifyEnv (blockExt.addEntry · { name := b.name, kind, title, tex := b.tex, assumptions := as, uses })

/-- Elaborates `assume` items, which are in scope for the rest of the block. -/
def withAssumptions {α : Type} (as : List (TSyntax ``gubbyAssume)) (k : Array Expr → BlockM α) (done : Array Expr := #[]) :
    BlockM α := do
  match as with
  | [] => k done
  | a :: as =>
    let `(gubbyAssume| assume $x:ident : $t:term) := a | throwUnsupportedSyntax
    let e ← elabProp t
    oblige #[] e
    let tex ← render (sentence e)
    modify fun b => { b with assumptions := b.assumptions.push (x.getId, e, tex) }
    controlAt TermElabM fun run => do withLocalDeclD x.getId (← raw e) fun h => run (withAssumptions as k (done.push h))

end Gubby
