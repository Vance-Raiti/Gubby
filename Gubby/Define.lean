import Gubby.Blocks
/-! Definitions: with a definiens (S2), and by clauses (S4). -/
open Lean Meta Elab Command
open Term hiding mkConst

namespace Gubby

/-! ## Definienda -/

structure Head where
  decl : Name
  form : Form
  wording? : Option Wording
  more : Array Wording
  args : Array Name
  notation? : Option String

/-- Names are words, so that they cannot carry prose of another style than Gubby's. -/
def checkName (s : String) : TermElabM Unit := do
  let ok := s.all fun c => c.isAlpha || c.isDigit || c == ' ' || c == '-' || c == '\'' || (greek.lookup c).isSome
  unless ok && (s.splitOn " ").length ≤ 8 && !s.isEmpty do throwError "'{s}' is not a name: a name is a few words"

/-- Notations are formulas: they cannot leave mathematics for text. -/
def checkNotation (s : String) : TermElabM Unit := do
  for bad in ["$", "\\text", "\\mbox", "\\hbox", "\\begin", "\\end", "\\input", "\\def", "%"] do
    if (s.splitOn bad).length > 1 then throwError "the notation '{s}' may not contain '{bad}'"

def regularPlural (s : String) : String :=
  let l := s.toList.reverse
  match l with
  | 'y' :: c :: _ => if "aeiou".toList.contains c then s ++ "s" else (s.dropEnd 1).toString ++ "ies"
  | 's' :: _ | 'x' :: _ | 'h' :: 'c' :: _ | 'h' :: 's' :: _ => s ++ "es"
  | _ => s ++ "s"

def parseName (form : Name) (n : TSyntax ``gubbyName) : TermElabM (Form × Wording) := do
  let some f := forms.lookup form | throwErrorAt n "Gubby has no term form '{form}'"
  let (sg, pl?) ← match n with
    | `(gubbyName| $s:str) => pure (s.getString, none)
    | `(gubbyName| $s:str / $p:str) => pure (s.getString, some p.getString)
    | _ => throwUnsupportedSyntax
  checkName sg
  let pl := pl?.getD (if f.cat == .N then regularPlural sg else sg)
  checkName pl
  return (f, { form, sg, pl })

def parseHead (decl : TSyntax `ident) (h : TSyntax ``gubbyHead) : TermElabM Head := do
  let `(gubbyHead| $f:ident $[$n:gubbyName]? $as:ident* $[written $w:str]? $als:gubbyAlias*) := h | throwUnsupportedSyntax
  let (form, wording?) ← match n with
    | some n => let (f, w) ← parseName f.getId n; pure (f, some w)
    | none =>
      match f.getId with
      | `term => pure ({ cat := .Term, args := 0, sg := "" }, none)
      | `formula => pure ({ cat := .Fo, args := 0, sg := "" }, none)
      | _ => throwErrorAt f "a term form needs a name; a notation alone is 'term' or 'formula'"
  let notation? := w.map (·.getString)
  if let some w := notation? then checkNotation w
  if wording?.isNone && notation?.isNone then throwErrorAt h "this definiendum has no term wording"
  let more ← als.mapM fun a => do
    let `(gubbyAlias| alias $f:ident $n:gubbyName) := a | throwUnsupportedSyntax
    let (f', w) ← parseName f.getId n
    unless f'.cat == form.cat do throwErrorAt a "the wordings of one symbol have the same category"
    return w
  return { decl := decl.getId, form, wording?, more, args := as.map (·.getId), notation? }

def findVar (groups : Array (Array Var)) (n : Name) : TermElabM Var := do
  let some v := groups.flatten.find? (·.name == n) | throwError "the argument '{n}' is not introduced"
  return v

def addSymbol (s : Symbol) : BlockM Unit := modifyEnv (symbolExt.addEntry · s)

def Head.symbol (h : Head) (block : Name) (pres? : Option Name) : Symbol :=
  { decl := h.decl, cat := h.form.cat, wording? := h.wording?, more := h.more, notation? := h.notation?, args := h.args,
    pres?, block }

/-- What an occurrence presupposes: that the arguments are what the definition's introduction says (M9). -/
def addPres (h : Head) (vars : Array Var) : BlockM (Option Name) := do
  -- the subject of a noun is presupposed to be nothing (S2 (c)): that it is what the introduction says is part of
  -- the noun's meaning
  let isSubject (i : Nat) := h.form.cat == .N && i == h.form.args
  let props ← (vars.mapIdx (·, ·)).filterMapM fun (i, v) => do
    if isSubject i then return none
    some <$> (do raw (← v.prop) : MetaM _)
  if props.isEmpty then return none
  let n := h.decl ++ `pres
  addDef n (← mkLambdaFVars (vars.map (·.fvar)) (props.pop.foldr mkAnd props.back!))
  return some n

def defining {α : Type} (ns : List Name) (k : BlockM α) : BlockM α := do
  let old := (← get).defining
  modify ({ · with defining := ns })
  let a ← k
  modify ({ · with defining := old })
  return a

/-- The definiendum of a term or a formula: its words with its notation, and its further wordings in brackets. -/
def headTeX (s : Symbol) (args : Array Expr) : BlockM String := defining [s.decl] do
  let e := mkAppN (mkConst s.decl) args
  let at' (n : Nat) : BlockM String := do
    return (← render (term (mkMData (KVMap.empty.insert `phrasing (.ofNat n)) e))).inText
  let first := if s.wording?.isSome && s.notation?.isSome then 1 else 0
  let mut out ← at' first
  for i in [0:s.more.size] do out := out ++ s!" ({← at' (first + 1 + i)})"
  return out

/-- The plural of a noun with its arguments, or with its notation, as in "free variables $\mathrm{FV}(t)$". -/
def nounHeads (s : Symbol) (args : Array Expr) : BlockM String := defining [s.decl] do
  match s.notation?, s.wording? with
  | some _, some w =>
    let t ← render (symbolTerm { s with wording? := none, more := #[] } 0 args)
    return s!"{← render (nameTeX s w.pl)} {t.inText}"
  | _, _ => render (noun (mkAppN (mkConst s.decl) args) .pl none)

/-! ## A definition with a definiens -/

def defineValue (h : Head) (hyps : Array Expr) (i? : Option (TSyntax ``gubbyIntro)) (v : TSyntax ``gubbyValue) :
    BlockM Unit := do
  let (n, body) ← match v with
    | `(gubbyValue| := $t:term) => pure (0, t)
    | `(gubbyValue| := ⟪$n:num⟫ $t:term) => pure (n.getNat, t)
    | _ => throwUnsupportedSyntax
  withGroups (introGroups i?) (outer := hyps) fun groups scope => do
    let vars ← h.args.mapM fun a => (findVar groups a : TermElabM _)
    let args := vars.map (·.fvar)
    let cat := h.form.cat
    let isNounAs := cat == .N && args.size == h.form.args
    if cat != .Term && cat != .Fo && !isNounAs && args.size != h.form.args + 1 then
      throwError "the term form of '{h.decl}' takes {h.form.args} argument(s), and then the subject"
    let e ←
      if isNounAs then (·.1) <$> elabNoun body
      else if cat == .Term then do
        let e ← elabTerm body none
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      else elabProp body
    let value ← if cat == .N && !isNounAs then pure (mkAnd (← raw (← vars.back!.prop)) e) else pure e
    addDef h.decl (← mkLambdaFVars args value)
    let pres? ← addPres h vars
    let s := h.symbol (← get).name pres?
    addSymbol s
    oblige scope e
    withShown groups do
      let intro ← introTeX groups
      let head := mkAppN (mkConst h.decl) args
      let subject : BlockM String := do
        let some x := args.back? | throwError "'{h.decl}' has no subject"
        return (← render (term x)).inText
      let predicated (intro : String) (subject : BlockM String) (head : Expr) : BlockM String := do
        statement `define.predicate n [("intro", intro), ("subject", ← subject),
          ("head", ← defining [h.decl] do render (do verbPhrase head.appFn! (← numberOf (args.back?.getD head)))),
          ("body", ← render (sentence e))]
      emit =<< match cat with
        | .Term => do statement `define.term n [("intro", intro), ("head", ← headTeX s args), ("body", (← render (term e)).inText)]
        | .N => do
          if isNounAs then
            if n == 0 then
              statement `define.nounAs n [("intro", intro),
                ("a head", article (← defining [h.decl] (render (noun head .sg none)))), ("a body", article (← render (noun e .sg none)))]
            else
              statement `define.nounAs n [("intro", intro), ("heads", ← nounHeads s args), ("bodies", ← render (noun e .pl none))]
          else
            predicated intro subject head
        | .AP | .VP => predicated intro subject head
        | _ => do statement `define.formula n [("intro", intro), ("head", ← headTeX s args), ("body", ← render (sentence e))]

/-! ## Definitions by clauses -/

structure ClauseGroup where
  head : Head
  params : List (TSyntax ``gubbyGroup)
  varying : List (TSyntax ``gubbyGroup)
  items : Array (TSyntax ``gubbyClause)

/-- One elaborated clause: what introduces its variables, its conclusion and its condition. -/
def withClause {α : Type} (hyps : Array Expr) (g : ClauseGroup) (c : TSyntax ``gubbyClause)
    (k : Array (Array Var) → Array Expr → Expr → Option Expr → BlockM α) : BlockM α := do
  let `(gubbyClause| | $[$i:gubbyIntro]? $t:term $[if $b:term]?) := c | throwUnsupportedSyntax
  withGroups g.params (outer := hyps) fun ps scope => do
    withGroups (introGroups i) (outer := hyps ++ scope) fun groups scope' => do
      let t ← elabProp t
      let b ← b.mapM fun b => (elabProp b : TermElabM _)
      withShown ps (k groups (scope ++ scope') t b)

/-- The premises that a condition gives, so that an inductive predicate can have them. -/
partial def withPremises {α : Type} (e : Expr) (k : Array Expr → BlockM α) : BlockM α := do
  let e := e.consumeMData.headBeta
  match_expr e with
  | True => k #[]
  | And a b => withPremises a fun as => withPremises b fun bs => k (as ++ bs)
  | Exists t p =>
    controlAt TermElabM fun run => withLocalDeclD (match p with | .lam n .. => n | _ => `x) t fun x => run do
      withPremises (p.beta #[x]) fun ps => k (#[x] ++ ps)
  | _ => controlAt TermElabM fun run => withLocalDeclD `h e fun h => run (k #[h])

/-- Replaces each use `f b` of a function that is being defined by a variable `call`, with the premise that it is
the value of `f` at `b`. -/
partial def withCalls {α : Type} (fns : Array (Expr × Expr)) (e : Expr) (k : Array Expr → Expr → BlockM α) : BlockM α := do
  let isFn (x : Expr) := fns.any (·.1 == x)
  let found := e.find? fun x => isFn x.getAppFn && x.getAppNumArgs > 0 && !x.hasLooseBVars &&
    x.getAppArgs.all fun a => (a.find? isFn).isNone
  match found with
  | none =>
    if (e.find? isFn).isSome then throwError "a function that is being defined is used under a binder"
    k #[] e
  | some c =>
    let some (_, graph) := fns.find? (·.1 == c.getAppFn) | throwError "unknown function"
    let t ← inferType c
    controlAt TermElabM fun run => withLocalDeclD `call t fun z => do
      withLocalDeclD `isCall (mkAppN graph (c.getAppArgs.push z)) fun h => run do
        withCalls fns (e.replace fun x => if x == c then some z else none) fun hs e => k (#[z, h] ++ hs) e

/-- Runs `k` with local variables of the given names and types. -/
def withDecls {α : Type} (ds : List (Name × Expr)) (k : Array Expr → BlockM α) (done : Array Expr := #[]) : BlockM α :=
  match ds with
  | [] => k done
  | (n, t) :: ds => controlAt TermElabM fun run => withLocalDeclD n t fun x => run (withDecls ds k (done.push x))

def addInductives (types : List InductiveType) : BlockM Unit := do
  for t in types do
    if (← getEnv).contains t.name then throwError "there is already an object '{t.name}'"
  addDecl (.inductDecl [] 0 types false)
  for t in types do
    mkRecOn t.name
    mkCasesOn t.name
  modify fun b => { b with decls := b.decls ++ (types.map (·.name)).toArray }

/-- Declares the symbols of a group of definitions by clauses: the least predicates that satisfy the clauses, or, for
functions, the graphs of the functions, from which the functions are chosen. -/
def declareGroup (hyps : Array Expr) (gs : Array ClauseGroup) : BlockM Unit := do
  -- the types of the arguments
  let argTypes ← gs.mapM fun g => withGroups (g.params ++ g.varying) (outer := hyps) fun groups _ => do
    let vars ← g.head.args.mapM fun a => (findVar groups a : TermElabM _)
    instantiateMVars (← mkForallFVars (vars.map (·.fvar)) (mkConst ``True))
  let resultTypes ← gs.mapM fun g =>
    if g.head.form.cat == .Term then (mkFreshTypeMVar : MetaM _) else pure (mkSort .zero)
  let setResult (t r : Expr) : Expr := t.replace fun x => if x.isConstOf ``True then some r else none
  let isFn (g : ClauseGroup) := g.head.form.cat == .Term
  let decls := (gs.zip (argTypes.zip resultTypes)).map fun (g, t, r) => (g.head.decl, setResult t r)
  let types : Array InductiveType ← withDecls decls.toList fun fs => do
    -- a first elaboration of the clauses of functions, for the types of their values
    for g in gs do
      if isFn g then for c in g.items do withClause hyps g c fun _ _ _ _ => pure ()
    let graphTypes ← gs.mapIdxM fun i g => do
      let r ← instantiateMVars resultTypes[i]!
      if r.hasExprMVar then throwError "the type of the values of '{g.head.decl}' cannot be determined"
      return setResult argTypes[i]! (if isFn g then .forallE `value r (mkSort .zero) .default else mkSort .zero)
    let names := gs.map fun g => if isFn g then g.head.decl ++ `graph else g.head.decl
    withDecls ((gs.map (·.head.decl ++ `graph)).zip graphTypes).toList fun Gs => do
      let toConst (e : Expr) : Expr := e.replaceFVars Gs (names.map (mkConst ·)) |>.replaceFVars fs (names.map (mkConst ·))
      gs.mapIdxM fun i g => do
        let ctors ← g.items.mapIdxM fun j c => withClause hyps g c fun _ scope t b? => do
          let t ← raw t
          let b ← match b? with | some b => raw b | none => pure (mkConst ``True)
          withPremises b fun ps => do
            let type ← match isFn g, t.eq? with
              | true, some (_, lhs, rhs) =>
                unless lhs.getAppFn == fs[i]! do throwErrorAt c "this clause does not give a value of '{g.head.decl}'"
                withCalls (fs.zip Gs) rhs fun hs rhs => do
                  mkForallFVars (scope ++ ps ++ hs) (mkAppN Gs[i]! (lhs.getAppArgs.push rhs))
              | true, none => throwErrorAt c "a clause for a function says what its value is"
              | false, _ =>
                unless t.getAppFn == fs[i]! do throwErrorAt c "this clause does not conclude with '{g.head.decl}'"
                mkForallFVars (scope ++ ps) t
            return { name := names[i]! ++ .mkSimple s!"clause_{j+1}", type := toConst (← instantiateMVars type) : Constructor }
        return { name := names[i]!, type := graphTypes[i]!, ctors := ctors.toList }
  if hyps.any fun h => types.any fun t => t.ctors.any (·.type.containsFVar h.fvarId!) then
    throwError "a definition cannot use a hypothesis"
  addInductives types.toList
  for g in gs do
    let h := g.head
    unless isFn g do
      let pres? ← withGroups (g.params ++ g.varying) (outer := hyps) fun groups _ => do
        addPres h (← h.args.mapM fun a => (findVar groups a : TermElabM _))
      addSymbol (h.symbol (← get).name pres?)
      continue
    let graph := mkConst (h.decl ++ `graph)
    let (value, pres, unique) ← forallTelescope (← inferType graph) fun xs _ => do
      let ys := xs.pop
      let β ← inferType xs.back!
      let g' ← mkLambdaFVars #[xs.back!] (mkAppN graph xs)
      let inst ← synthInstance (← mkAppM ``Nonempty #[β])
      let val := mkAppN (mkConst ``Classical.epsilon [← getLevel β]) #[β, inst, g']
      let uniq ← withLocalDeclD `y' β fun y' => do
        mkForallFVars (xs.push y') (← mkArrow (mkAppN graph xs) (← mkArrow (mkAppN graph (ys.push y')) (← mkEq xs.back! y')))
      return (← mkLambdaFVars ys val, ← mkLambdaFVars ys (← mkAppM ``Exists #[g']), uniq)
    addDef h.decl value
    addDef (h.decl ++ `pres) pres
    addSymbol (h.symbol (← get).name (some (h.decl ++ `pres)))
    modify fun b => { b with obligations := b.obligations.push unique, functions := b.functions.push (h.decl, unique) }

/-- For each clause of a function, the theorem that the function has the value that the clause gives. -/
partial def addEquations (hyps : Array Expr) (proofs : Array (Expr × Expr)) : BlockM Unit := do
  for (f, unique) in (← get).functions do
    let some (_, uniq) := proofs.find? (·.1 == unique) | throwError "the values of '{f}' are not known to be unique"
    let info ← getConstInfoInduct (f ++ `graph)
    for c in info.ctors do
      let (type, pf) ← go f uniq (mkConst c) (← getConstInfo c).type #[]
      let n := f ++ c.componentsRev.head!
      addTheorem n hyps type pf
where
  /-- Applies the constructor `e` to variables, and to `f b` for each value `call` of `f` at `b`. -/
  go (f : Name) (uniq e type : Expr) (xs : Array Expr) : MetaM (Expr × Expr) := do
    match type with
    | .forallE n d b _ =>
      if n == `call then
        let .forallE _ g b' _ := b | throwError "a call has no graph"
        -- `g` is `graph b call`
        let graph := g.appFn!
        let ex ← withLocalDeclD `y d fun y => do mkAppM ``Exists #[← mkLambdaFVars #[y] (mkApp graph y)]
        withLocalDeclD `defined ex fun h => do
          let .const gn _ := graph.getAppFn | throwError "a call has no graph"
          let z := mkAppN (mkConst gn.getPrefix) graph.getAppArgs
          let hz ← mkAppM ``Classical.epsilon_spec #[h]
          go f uniq (mkApp2 e z hz) (b'.instantiateRev #[z, hz]) (xs.push h)
      else withLocalDeclD n d fun x => go f uniq (mkApp e x) (b.instantiate1 x) (xs.push x)
    | _ =>
      let args := type.getAppArgs
      let as := args.pop
      let fa := mkAppN (mkConst f) as
      let ex ← withLocalDeclD `y (← inferType args.back!) fun y => do
        mkLambdaFVars #[y] (mkAppN type.getAppFn (as.push y))
      let h ← mkAppOptM ``Exists.intro #[none, ex, args.back!, e]
      let hf ← mkAppM ``Classical.epsilon_spec #[h]
      let pf := mkAppN uniq (as ++ #[fa, args.back!, hf, e])
      return (← mkForallFVars xs (← mkEq fa args.back!), ← mkLambdaFVars xs pf)

/-- Renders a group of definitions by clauses, and adds the obligations of their clauses. The symbols are constants
by now. -/
def renderGroup (hyps : Array Expr) (g : ClauseGroup) : BlockM Unit := do
  let some s := symbol? (← getEnv) g.head.decl | throwError "'{g.head.decl}' is not a symbol"
  let shown ← g.items.toList.mapM fun c => withClause hyps g c fun groups scope t b? => do
    match b? with
    | some b =>
      oblige scope b
      controlAt TermElabM fun run => do withLocalDeclD `h (← raw b) fun h => run (oblige (scope.push h) t)
    | none => oblige scope t
    withShown groups do
      let intro ← introTeX groups
      match b? with
      | some b => statement `clause.if 0 [("intro", intro), ("conclusion", ← render (sentence t)), ("body", ← render (sentence b))]
      | none => statement `clause 0 [("intro", intro), ("conclusion", ← render (sentence t))]
  let shown := "\\begin{gubbyclauses}" ++ String.join (shown.map ("\n\\item " ++ ·)) ++ "\n\\end{gubbyclauses}"
  withGroups g.params (outer := hyps) fun ps _ => withGroups g.varying (outer := hyps) fun os _ => do
    let args ← g.head.args.mapM fun a => (do return (← findVar (ps ++ os) a).fvar : TermElabM _)
    let head := mkAppN (mkConst s.decl) args
    withShown (ps ++ os) do
      let onSubject := g.head.args.back? == (os.flatten.back?.map (·.name)) && os.flatten.size == 1
      emit =<< match s.cat, onSubject with
        | .Term, _ => do statement `clauses.term 0 [("intro", ← introTeX (ps ++ os)), ("head", ← headTeX s args), ("clauses", shown)]
        | .N, true => do statement `clauses.noun 0 [("intro", ← introTeX ps),
            ("heads", ← defining [s.decl] (render (noun head.appFn! .pl none))), ("clauses", shown)]
        | .VP, true => do statement `clauses.verb 0 [("intro", ← introTeX ps),
            ("subjects", ← render (noun (os.flatten.back!).noun .pl none)),
            ("heads", ← defining [s.decl] (render (verbPhrase head.appFn! .pl))), ("clauses", shown)]
        | _, _ => do statement `clauses.other 0 [("intro", ← introTeX (ps ++ os)),
            ("sentence", ← defining [s.decl] (render (sentence head))), ("clauses", shown)]

/-! ## The block -/

def bySeq? (b : Option (TSyntax ``gubbyBy)) : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
  match b with
  | some b => match b with
    | `(gubbyBy| by $t:tacticSeq) => some t
    | _ => none
  | none => none

def definitions (hyps : Array Expr) (ds : List (TSyntax ``gubbyDefine)) (group : Array ClauseGroup := #[]) : BlockM Unit := do
  let flush : BlockM Unit := do
    unless group.isEmpty do
      declareGroup hyps group
      for g in group do renderGroup hyps g
  match ds with
  | [] => flush
  | d :: ds =>
    withRef d do
    match d with
    | `(gubbyDefine| define $n:ident $[$i:gubbyIntro]? $h:gubbyHead $v:gubbyValue) =>
      flush
      defineValue (← parseHead n h) hyps i v
      definitions hyps ds
    | `(gubbyDefine| define $n:ident $[$i:gubbyIntro]? $h:gubbyHead $c:gubbyClauses) =>
      let `(gubbyClauses| clauses $[on $os:gubbyGroup,*]? $cs:gubbyClause*) := c | throwUnsupportedSyntax
      let varying := match os with | some os => os.getElems.toList | none => []
      definitions hyps ds (group.push { head := ← parseHead n h, params := introGroups i, varying, items := cs })
    | _ => throwUnsupportedSyntax

end Gubby
