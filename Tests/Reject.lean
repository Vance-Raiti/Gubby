import Tests.Base
open Gubby.Text
/-! Blocks that Gubby rejects. -/
set_option linter.unusedVariables false

-- an obligation without a proof
/-- the automation cannot prove 1 obligation(s) -/
#guard_msgs (error, substring := true) in
remark unproved
  says forEvery t : tm, small t

-- `sorry`
/-- depends on 'sorry' -/
#guard_msgs (error, substring := true) in
remark sorried
  says forEvery t : tm, small t
  by sorry

-- an axiom that does not come from a system block
axiom allSmall : ∀ t, small t
/-- depends on the axiom 'allSmall' -/
#guard_msgs (error, substring := true) in
remark foreign
  says forEvery t : tm, small t
  by exact fun t _ => allSmall t

-- the same, through a theorem
theorem hidden : ∀ t, small t := allSmall
/-- depends on the axiom 'allSmall' -/
#guard_msgs (error, substring := true) in
result theorem foreignResult
  states forEvery t : tm, small t
  by exact fun t _ => hidden t

-- a definition whose presupposition fails: "the" needs exactly one
/-- the automation cannot prove 1 obligation(s) -/
#guard_msgs (error, substring := true) in
definition notUnique
  define aTerm the "small term" := the (modified tm small)

-- a Lean expression that no kind or symbol gives
/-- this is not a Gubby expression that can be rendered as a sentence -/
#guard_msgs (error, substring := true) in
remark raw
  says True ∧ True

-- text in a notation
/-- may not contain '\text' -/
#guard_msgs (error, substring := true) in
definition smuggled
  define smuggledTerm for X : name => term X written "⟨X⟩ \\text{ which is obviously nice}" := constant X

-- a term form that Gubby does not have
/-- Gubby has no term form 'enjoys' -/
#guard_msgs (error, substring := true) in
definition ownForm
  define happy for t : tm => enjoys "life" t := small t

-- a phrasing that Gubby does not have
/-- has no phrasing 7 -/
#guard_msgs (error, substring := true) in
remark ownPhrasing
  says (forEvery X : name, small (constant X))⟪7⟫

-- a result whose proof has a false step is rejected as a whole
/-- the automation cannot prove this -/
#guard_msgs (error, substring := true) in
result theorem badProof
  states forEvery X : name, small (constant X)
  proof
    let X : name
    have wrong : large (constant X)
  qed

-- a predicate under a negation in its own definition
/-- non positive occurrence -/
#guard_msgs (error, substring := true) in
definition liar
  define lying for t : tm => adjective "lying" t clauses
    | lying t if isNot t lying

-- the clauses of a function disagree
/-- the automation cannot prove 1 obligation(s) -/
#guard_msgs (error, substring := true) in
definition twoValued
  define twoValued the "value of two terms" clauses
    | for X : name => equals twoValued (constant X)

-- nothing of a rejected block stays
run_cmd
  let env ← Lean.getEnv
  for n in [`unproved, `sorried, `foreign, `foreignResult, `notUnique, `aTerm, `smuggledTerm, `happy, `badProof, `lying, `twoValued] do
    if env.contains n || (Gubby.block? env n).isSome || (Gubby.symbol? env n).isSome then
      throwError "'{n}' was rejected, but is in the environment"

display "Tests" where terms, applyAll, parity, large, least
