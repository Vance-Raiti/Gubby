import Gubby.Kinds
/-!
The meanings `M_k` (F1) of Gubby's built-in kinds. Their phrasings are in `Gubby.Phrasings`.
-/

namespace Gubby.Text

/-! ## Sentences -/
section
variable {α : Type}

def every (N : α → Prop) (B : α → Prop) : Prop := ∀ x, N x → B x

def everyFamily (N : α → Prop) (B : List α → Prop) : Prop := ∀ X, (∀ x ∈ X, N x) → B X

def exist (N : α → Prop) (B : α → Prop) : Prop := ∃ x, N x ∧ B x

def thereIs (N : α → Prop) : Prop := ∃ x, N x

def thereIsNo (N : α → Prop) : Prop := ¬ ∃ x, N x

def ifThen (A B : Prop) : Prop := A → B

def iff (A B : Prop) : Prop := A ↔ B

def both (A B : Prop) : Prop := A ∧ B

def either (A B : Prop) : Prop := A ∨ B

/-- The predicate `P` said of the subject `x`. It is only needed for a compound predicate. -/
def does (x : α) (P : α → Prop) : Prop := P x

def isNot (x : α) (P : α → Prop) : Prop := ¬ P x

def equals (x y : α) : Prop := x = y

def differs (x y : α) : Prop := x ≠ y

def eachIs (N : α → Prop) (P : α → Prop) : Prop := ∀ x, N x → P x

def eachOf (X : List α) (P : α → Prop) : Prop := ∀ x ∈ X, P x

def noneOf (X : List α) (P : α → Prop) : Prop := ∀ x ∈ X, ¬ P x

/-- The members of the list `Ss` are sentences, each shown as an item. -/
def allHold (Ss : List Prop) : Prop := Ss.foldr And True

def oneHolds (Ss : List Prop) : Prop := Ss.foldr Or False

end

/-! ## Nouns and verb phrases -/
section
variable {α : Type}

def suchThat (N : α → Prop) (B : α → Prop) : α → Prop := fun x => N x ∧ B x

def that (N : α → Prop) (P : α → Prop) : α → Prop := fun x => N x ∧ P x

def modified (N : α → Prop) (A : α → Prop) : α → Prop := fun x => N x ∧ A x

/-- A noun and a formula that starts with its variable, as in "closed term $p:\bot$". -/
def withFormula (N : α → Prop) (F : α → Prop) : α → Prop := fun x => N x ∧ F x

def bothDo (P Q : α → Prop) : α → Prop := fun x => P x ∧ Q x

def eitherDo (P Q : α → Prop) : α → Prop := fun x => P x ∨ Q x

end

/-! ## Terms -/

/-- "The N": that there is exactly one is an obligation. -/
noncomputable def the {α : Type} [Nonempty α] (N : α → Prop) : α := Classical.epsilon N

/-- The members of a family from place `m + 1` on. -/
def after {α : Type} (m : Nat) (X : List α) : List α := X.drop m

/-- The first `m` members of a family. -/
def upTo {α : Type} (m : Nat) (X : List α) : List α := X.take m

end Gubby.Text
