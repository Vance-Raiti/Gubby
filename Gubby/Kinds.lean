import Lean
/-!
Expressions of MPL Theory (F1). An expression is a Lean term built from *kinds*. The meaning `M_k` of a
built-in kind is the Lean definition itself; its phrasings (F3) are in the table `kinds`.
The phrasing number of an expression is written after it, as in `e⟪1⟫`, and is 0 where it is omitted.
-/
open Lean Meta Elab

namespace Gubby

/-- The category of a kind, as far as rendering needs it. -/
inductive Cat | S | N | AP | VP | NP | Fo | Term
  deriving Inhabited, BEq, Repr

structure KindInfo where
  cat : Cat
  phrasings : Array String
  deriving Inhabited

/-- The number of the phrasing that an expression names. -/
syntax:max (name := phrased) term:max "⟪" num "⟫" : term

@[term_elab phrased] def elabPhrased : Term.TermElab := fun stx ty? => do
  match stx with
  | `($e:term⟪$n:num⟫) => return mkMData (KVMap.empty.insert `phrasing (.ofNat n.getNat)) (← Term.elabTerm e ty?)
  | _ => throwUnsupportedSyntax

end Gubby
