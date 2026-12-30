import Tests.Base
open Gubby.Text

-- A text uses what another accepted.
result theorem constantsNotLarge "Constants are not large"
  states forEvery X : name, isNot (constant X) large
  proof
    let X : name
    claim isSmall : small (constant X)
    suppose isLarge : large (constant X)
    have no : isNot (constant X) small by exact isLarge
  qed by
    intro X hX h
    exact h (isSmall X hX)

result proposition usesLeast
  states thereIs (suchThat tm (fun t => equals t least))
  by exact ⟨least, trivial, rfl⟩
display "Imported" where constantsNotLarge, usesLeast
