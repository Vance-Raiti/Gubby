import Gubby.Define
/-! The blocks (U3) as Lean commands: definitions, results with their proofs, remarks, examples and systems. -/
open Lean Meta Elab Command
open Term hiding mkConst

namespace Gubby

def sayAll (hyps : Array Expr) (ss : Array (TSyntax ``gubbySays)) : BlockM Unit := do
  for s in ss do
    let `(gubbySays| says $t:term) := s | throwUnsupportedSyntax
    let e ← withRef t (elabProp t)
    oblige hyps e (isClaim := true)
    emit (← statement `assert 0 [("body", ← render (sentence e))])

def lctxProp {α : Type} (n : Name) (e : Expr) (k : Expr → BlockM α) : BlockM α := do
  let e ← raw e
  controlAt TermElabM fun run => withLocalDeclD n e fun h => run (k h)

/-! ## Results and proofs -/

/-- What a proof has shown so far, with its variables and assumptions abstracted. -/
structure Facts where
  /-- The variables and assumptions that the proof has introduced. -/
  opened : Array Expr := #[]
  /-- Each fact, as a local hypothesis, with its proof. -/
  shown : Array (Expr × Expr) := #[]

/-- Proves `e` in the present context, with the source's proof or the automation. -/
def prove (e : Expr) (b? : Option (TSyntax ``gubbyBy)) : BlockM Expr := do
  let goal ← raw e
  match ← tryAuto goal, bySeq? b? with
  | some p, _ => return p
  | none, some t => proveBy goal t
  | none, none => throwError "the automation cannot prove this. Prove it after 'by':{indentExpr goal}"

mutual

/-- Runs the steps of a proof, and then `k`, which proves the goal. The result does not depend on the facts. -/
partial def steps (hyps : Array Expr) (ss : List (TSyntax `gubbyStep)) (st : Facts) (claims : Bool)
    (k : Facts → BlockM Expr) : BlockM Expr := do
  match ss with
  | [] => k st
  | s :: ss => withRef s do
    let scope := hyps ++ st.shown.map (·.1) ++ st.opened
    let addFact (n : TSyntax `ident) (e pf : Expr) : BlockM Expr := do
      let closed ← mkForallFVars st.opened (← raw e)
      let pf ← mkLambdaFVars st.opened (← instantiateMVars pf)
      controlAt TermElabM fun run => withLocalDeclD n.getId closed fun h => run do
        let r ← steps hyps ss { st with shown := st.shown.push (h, pf) } claims k
        return (← instantiateMVars r).replaceFVar h pf
    match s with
    | `(gubbyStep| let $g:gubbyGroup) =>
      withGroups [g] (outer := scope) fun groups vars => do
        withShown groups do
          let g := groups[0]!
          let vs ← g.toList.mapM fun v => return s!"${(← (← render (term v.fvar)).inMath)}$"
          let many := g.size > 1 || g[0]!.name != g[0]!.shown
          let n ← render (noun g[0]!.noun (if many then .pl else .sg) none)
          emit (← statement (if many then `letBe.plural else `letBe) 0 [("vars", joinAnd vs), ("noun", if many then n else article n)])
        steps hyps ss { st with opened := st.opened ++ vars } claims k
    | `(gubbyStep| suppose $n:ident : $t:term) =>
      let e ← elabProp t
      oblige scope e
      emit (← statement `suppose 0 [("body", ← render (sentence e))])
      lctxProp n.getId e fun h => steps hyps ss { st with opened := st.opened.push h } claims k
    | `(gubbyStep| have $n:ident : $t:term $[$b:gubbyBy]?) =>
      let e ← elabProp t
      oblige scope e
      emit (← statement `assert 0 [("body", ← render (sentence e))])
      addFact n e (← prove e b)
    | `(gubbyStep| claim $n:ident : $t:term $[$p:gubbyProof]?) =>
      unless claims do throwError "a claim cannot contain a claim"
      let e ← elabProp t
      oblige scope e
      emit "\\begin{gubbyblock}{Claim}{}{}"
      emit (← statement `assert 0 [("body", ← render (sentence e))])
      emit "\\end{gubbyblock}"
      addFact n e (← proveWith scope e p false)
    | _ => throwUnsupportedSyntax

/-- A proof of `e`. The proof's own text is shown, and the proofs that Lean alone reads are not. -/
partial def proveWith (hyps : Array Expr) (e : Expr) (p? : Option (TSyntax ``gubbyProof)) (claims : Bool) : BlockM Expr := do
  match p? with
  | none => prove e none
  | some p =>
    match p with
    | `(gubbyProof| $b:gubbyBy) => prove e (some b)
    | `(gubbyProof| proof $ss:gubbyStep* qed $[$b:gubbyBy]?) =>
      emit "\\begin{gubbyproof}"
      let pf ← steps hyps ss.toList {} claims fun _ => do
        emit "\\end{gubbyproof}"
        prove e b
      instantiateMVars pf
    | _ => throwUnsupportedSyntax

end

/-! ## Systems -/

def addAxiom (name : Name) (type : Expr) : BlockM Unit := do
  let type ← instantiateMVars type
  if (← getEnv).contains name then throwError "there is already an object '{name}'"
  if type.hasFVar then throwError "'{name}' uses a variable that is not among its arguments:{indentExpr type}"
  addDecl (.axiomDecl { name, levelParams := [], type, isUnsafe := false })
  modifyEnv (systemAxiomExt.addEntry · name)

/-- Gives a fact to the automation. -/
def teach (name : Name) : MetaM Unit := do
  try addSimpTheorem gubbySimp name true false .global 1000 catch _ => pure ()

/-- That a fundamental type has an object: assumed, or shown with a constructor. -/
def addNonempty (T : Name) (ctors : List Constructor) : BlockM Unit := do
  let n := T ++ `nonempty
  let type ← mkAppM ``Nonempty #[mkConst T]
  if ctors.isEmpty then addAxiom n type
  else
    let mut done := false
    for c in ctors do
      if done then break
      let pf? ← try
          forallTelescope (← getConstInfo c.name).type fun xs _ => do
            let vs ← xs.mapM fun x => do
              let t ← inferType x
              let inst ← synthInstance (← mkAppM ``Nonempty #[t])
              mkAppOptM ``Classical.choice #[t, inst]
            some <$> mkAppM ``Nonempty.intro #[mkAppN (mkConst c.name) vs]
        catch _ => pure none
      if let some pf := pf? then addTheorem n #[] type pf; done := true
    unless done do throwError "no constructor of '{T}' gives an object by itself"
  addInstance n .global 1000

/-- The noun for the objects of a type, which every object of the type falls under. -/
def addObjectNoun (n : Name) (T : Expr) (w : TSyntax ``gubbyName) : BlockM Unit := do
  let (form, w) ← parseName `noun w
  addDef n (.lam `x T (mkConst ``True) .default)
  addSymbol { decl := n, cat := form.cat, wording? := some w, notation? := none, args := #[`x], block := (← get).name }
  let all ← withLocalDeclD `x T fun x => do
    mkForallFVars #[x] (← mkEq (mkApp (mkConst n) x) (mkConst ``True))
  addTheorem (n ++ `all) #[] all (.lam `x T (← mkEqRefl (mkConst ``True)) .default)
  teach (n ++ `all)
  let heads ← defining [n] (render (noun (mkConst n) .pl none))
  emit (← statement `primitive.object 0 [("heads", heads)])

def primitive (p : TSyntax `gubbyPrimitive) : BlockM Unit := withRef p do
  match p with
  | `(gubbyPrimitive| object $T:ident : $n:ident $w:gubbyName $cs:gubbyCtor*) =>
    let T' := T.getId
    let ctors ← withLocalDeclD T' (mkSort 1) fun t => cs.toList.mapM fun (c : TSyntax ``gubbyCtor) => do
      let `(gubbyCtor| | $c:ident $bs:bracketedBinder*) := c | throwUnsupportedSyntax
      elabBinders bs fun xs => do
        synthesizeSyntheticMVarsNoPostponing
        let type ← instantiateMVars (← mkForallFVars xs t)
        return { name := T' ++ c.getId, type := type.replaceFVar t (mkConst T') : Constructor }
    if ctors.isEmpty then addAxiom T' (mkSort 1)
    else
      if (← getEnv).contains T' then throwError "there is already an object '{T'}'"
      addDecl (.inductDecl [] 0 [{ name := T', type := mkSort 1, ctors }] false)
      mkRecOn T'; mkCasesOn T'; mkNoConfusion T'
      mkInjectiveTheorems T'
      for c in ctors do teach (c.name ++ `injEq)
    addNonempty T' ctors
    addObjectNoun n.getId (mkConst T') w
  | `(gubbyPrimitive| object ($T:term) : $n:ident $w:gubbyName) =>
    let T ← elabType T
    synthesizeSyntheticMVarsNoPostponing
    addObjectNoun n.getId (← instantiateMVars T) w
  | `(gubbyPrimitive| predicate $n:ident $[$i:gubbyIntro]? $h:gubbyHead $[:= $c:ident]?) =>
    let h ← parseHead n h
    if h.form.cat == .Term then throwError "a primitive term is a function"
    withGroups (introGroups i) fun groups _ => do
      let vars ← h.args.mapM fun a => (findVar groups a : TermElabM _)
      match c with
      | some c =>
        let e ← elabProp (← `($c $(← vars.mapM fun v => return mkIdent v.name)*))
        addDef h.decl (← mkLambdaFVars (vars.map (·.fvar)) e)
      | none => addAxiom h.decl (← mkForallFVars (vars.map (·.fvar)) (mkSort .zero))
      addSymbol (h.symbol (← get).name (← addPres h vars))
      withShown groups do
        let e := mkAppN (mkConst h.decl) (vars.map (·.fvar))
        emit (← statement `primitive.pred 0 [("intro", ← introTeX groups), ("body", ← defining [h.decl] (render (sentence e)))])
  | `(gubbyPrimitive| function $n:ident $[$i:gubbyIntro]? $h:gubbyHead : $t:term $[:= $c:ident]?) =>
    let h ← parseHead n h
    unless h.form.cat == .Term do throwError "a primitive function is a term"
    withGroups (introGroups i) fun groups scope => do
      let vars ← h.args.mapM fun a => (findVar groups a : TermElabM _)
      let args := vars.map (·.fvar)
      let (N, α) ← elabNoun t
      oblige scope N
      match c with
      | some c =>
        let e ← elabTermEnsuringType (← `($c $(← vars.mapM fun v => return mkIdent v.name)*)) α
        synthesizeSyntheticMVarsNoPostponing
        addDef h.decl (← mkLambdaFVars args (← instantiateMVars e))
      | none => addAxiom h.decl (← mkForallFVars args α)
      let s := h.symbol (← get).name (← addPres h vars)
      addSymbol s
      -- the noun of its values
      let e := mkAppN (mkConst h.decl) args
      let isN ← mkForallFVars scope (← raw (N.beta #[e]))
      match ← tryAuto isN with
      | some p => addTheorem (h.decl ++ `is) #[] isN p
      | none => addAxiom (h.decl ++ `is) isN
      teach (h.decl ++ `is)
      withShown groups do
        let N ← render (noun N .sg none)
        emit (← statement `primitive.func 0 [("intro", ← introTeX groups), ("head", ← headTeX s args), ("a noun", article N)])
  | `(gubbyPrimitive| fact $n:ident : $t:term) =>
    let e ← elabProp t
    oblige #[] e
    addAxiom n.getId (← raw e)
    teach n.getId
    emit (← statement `assert 0 [("body", ← render (sentence e))])
  | _ => throwUnsupportedSyntax

/-! ## Blocks -/

def envName (kind title label : String) : String := "\\begin{gubbyblock}{" ++ kind ++ "}{" ++ title ++ "}{" ++ label ++ "}"

/-- Elaborates a block, and returns its kind and title. The outermost block is accepted at its end. -/
partial def block (b : TSyntax `gubbyBlock) (top : Bool) : BlockM (String × String) := do
  let finish (kind title : String) (hyps : Array Expr) (b? : Option (TSyntax ``gubbyBy)) : BlockM (String × String) := do
    addEquations hyps (← discharge hyps (bySeq? b?))
    if top then accept kind title hyps
    else unless hyps.isEmpty do throwError "only an outermost block can take a hypothesis"
    return (kind, title)
  match b with
  | `(gubbyBlock| definition $_ $as:gubbyAssume* $ds:gubbyDefine* $xs:gubbyAlso* $[$b:gubbyBy]?) =>
    withAssumptions as.toList fun hyps => do
      definitions hyps ds.toList
      for x in xs do
        let `(gubbyAlso| also $t:term) := x | throwUnsupportedSyntax
        let e ← elabProp t
        oblige hyps e (isClaim := true)
        emit (← statement `assert 0 [("body", ← render (sentence e))])
      finish "Definition" "" hyps b
  | `(gubbyBlock| remark $_ $as:gubbyAssume* $ss:gubbySays* $[$b:gubbyBy]?) =>
    withAssumptions as.toList fun hyps => do sayAll hyps ss; finish "Remark" "" hyps b
  | `(gubbyBlock| illustration $_ $as:gubbyAssume* $ss:gubbySays* $[$b:gubbyBy]?) =>
    withAssumptions as.toList fun hyps => do sayAll hyps ss; finish "Example" "" hyps b
  | `(gubbyBlock| result inferring $k:resultKind $n:ident $[$w:str]? $as:gubbyAssume* states $t:term $[$p:gubbyProof]?) =>
    unless as.isEmpty do throwError "a rule of inference cannot have hypotheses that are only assumed"
    let r ← result' n as t p (finish (kindName k) (← title w))
    teach n.getId
    return r
  | `(gubbyBlock| result $k:resultKind $n:ident $[$w:str]? $as:gubbyAssume* states $t:term $[$p:gubbyProof]?) =>
    result' n as t p (finish (kindName k) (← title w))
  | `(gubbyBlock| system $_ $ps* endsystem) =>
    unless top do throwError "a system cannot be inside another block"
    for p in ps do
      let p := if p.raw.isOfKind nullKind then p.raw[0] else p.raw
      if isBlock p then
        let b : TSyntax `gubbyBlock := ⟨p⟩
        let s ← get
        set { s with obligations := #[], functions := #[], tex := "" }
        let (kind, title) ← block b false
        let s' ← get
        set { s' with tex := s.tex ++ envName kind title "" ++ "\n" ++ s'.tex ++ "\\end{gubbyblock}\n",
                      obligations := s.obligations, functions := s.functions }
      else primitive ⟨p⟩
    finish "System" "" #[] none
  | _ => throwUnsupportedSyntax
where
  kindName (k : TSyntax ``resultKind) : String := capitalize ((k.raw.reprint.getD "").trimAscii.toString)
  title (w : Option (TSyntax `str)) : TermElabM String := do
    if let some w := w then checkName w.getString; return w.getString
    return ""
  isBlock (p : Syntax) : Bool :=
    ["definition ", "remark ", "illustration ", "result "].any fun s => p[0].getAtomVal.trimAscii == s.trimAscii
  result' (n : TSyntax `ident) (as : Array (TSyntax ``gubbyAssume)) (t : Term) (p : Option (TSyntax ``gubbyProof))
      (finish : Array Expr → Option (TSyntax ``gubbyBy) → BlockM (String × String)) : BlockM (String × String) := do
    withAssumptions as.toList fun hyps => do
      let e ← elabProp t
      oblige hyps e
      emit (← statement `assert 0 [("body", ← render (sentence e))])
      let pf ← proveWith hyps e p true
      addTheorem n.getId hyps (← raw e) pf
      finish hyps none

def blockName (b : TSyntax `gubbyBlock) : Name :=
  (b.raw.getArgs.find? (·.isIdent)).elim .anonymous (·.getId)

/-- Runs an outermost block. If it is rejected, nothing of it stays in the environment. -/
@[command_elab blockCmd] def elabBlock : CommandElab := fun stx => do
  let b : TSyntax `gubbyBlock := ⟨stx[0]⟩
  let env ← getEnv
  let old := (← get).messages
  modify ({ · with messages := {} })
  try
    liftTermElabM <| withoutErrToSorry do
      let _ ← (block b true).run { name := blockName b }
    if (← get).messages.hasErrors then setEnv env
  catch e => setEnv env; modify (fun s => { s with messages := old ++ s.messages }); throw e
  modify fun s => { s with messages := old ++ s.messages }

@[command_elab displayCmd] def elabDisplay : CommandElab := fun stx => do
  let `(display $t:str where $ns,*) := stx | throwUnsupportedSyntax
  let ns := ns.getElems
  for n in ns do
    if (block? (← getEnv) n.getId).isNone then throwErrorAt n "there is no accepted block '{n.getId}'"
  modifyEnv (displayExt.addEntry · { title := t.getString, blocks := ns.map (·.getId) })

end Gubby
