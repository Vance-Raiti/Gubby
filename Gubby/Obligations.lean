import Gubby.Render
/-!
Presuppositions and obligations (M9, M10), found by walking through the meaning of an expression. What commands a
condition is in the local context when the condition is reached.
-/
open Lean Meta

namespace Gubby

/-- Unfolds the built-in kinds, so that a meaning is stated with Lean's connectives, as Lean's `inductive` and the
automation need. -/
partial def raw (e : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars e) (pre := fun e => do
    let e := e.consumeMData.headBeta
    if e.isAppOf ``List.foldr then
      let as := e.getAppArgs
      if as.size == 5 && (as[2]!.isConstOf ``And || as[2]!.isConstOf ``Or) then
        let e' ← whnfD e
        if e' != e then return .visit e'
    if let .const c _ := e.getAppFn then
      if let some k := kinds.lookup c then
        if k.cat != .Term then
          if let some e' ← delta? e then return .visit e'.headBeta
    return .continue e)

structure ObligationState where
  /-- The variables and hypotheses in scope. -/
  scope : Array Expr := #[]

/-- `Γ ▷ D`, closed over its scope. -/
partial def collect (st : ObligationState) (out : IO.Ref (Array Expr)) (e : Expr) : MetaM Unit := do
  let e := e.consumeMData.headBeta
  let add (goal : Expr) : MetaM Unit := do
    let o ← mkForallFVars st.scope (← raw goal)
    unless (← out.get).contains o do out.modify (·.push o)
  let under (n : Name) (d : Expr) (k : ObligationState → Expr → MetaM Unit) : MetaM Unit :=
    withLocalDeclD n d fun x => k { st with scope := st.scope.push x } x
  match e with
  | .forallE n d b _ =>
    if ← isProp d then collect st out d
    under n d fun st x => collect st out (b.instantiate1 x)
  | .lam n d b _ => under n d fun st x => collect st out (b.instantiate1 x)
  | _ =>
  match_expr e with
  | And a b => collect st out a; under `h a fun st _ => collect st out b
  | Or a b => collect st out a; under `h (mkNot a) fun st _ => collect st out b
  | Not a => collect st out a
  | Iff a b => collect st out a; collect st out b
  | Exists _ p => collect st out p
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let env ← getEnv
    let sym? : Option Symbol := match f with
      | .const c _ => symbol? env c
      | _ => none
    if let some s := sym? then
      if let some p := s.pres? then
        if args.size ≥ s.args.size then
          if let some goal ← delta? (mkAppN (← mkConstWithLevelParams p) (args.take s.args.size)) then add goal.headBeta
    if f.isConstOf ``Text.the && args.size == 3 then
      let n := args[2]!
      let α := args[0]!
      add (← withLocalDeclD `x α fun x => do
        let only ← withLocalDeclD `y α fun y => do
          mkForallFVars #[y] (← mkArrow (n.beta #[y]) (← mkEq y x))
        mkAppM ``Exists #[← mkLambdaFVars #[x] (mkAnd (n.beta #[x]) only)])
    let info ← getFunInfoNArgs f args.size
    for (a, i) in args.zip info.paramInfo do
      if i.isExplicit then collect st out a

/-- The fixed automation, which is tried before the source's own proof. -/
macro "gubby_auto" : tactic =>
  `(tactic| (intros; first
    | trivial
    | assumption
    | (simp_all [gubby]; done)
    | (simp_all; done)
    | (apply Exists.intro; constructor <;> first | trivial | assumption)
    | (rename_i h h'; cases h <;> cases h' <;> simp_all [gubby]; done)))

end Gubby
