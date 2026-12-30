import Gubby
open Gubby.Text
set_option linter.unusedVariables false

system terms
  object Name' : name "name"
  object Tm : tm "term" | c (X : Name') | app (t u : Tm)
  object (List Tm) : tms "list of terms" / "lists of terms"
  function constant for X : name => term X written "⟨X⟩" : tm := Tm.c
  function apply for t u : tm => term t u written "(⟨t⟩~⟨u⟩)" : tm := Tm.app
  predicate small for t : tm => adjective "small" t
  predicate below for t u : tm => verbObject "precedes" / "precede" u t
  fact smallConstants : forEvery X : name, small (constant X)
endsystem

-- A recursive function.
definition applyAll
  define applyAll term t us written "(⟨t⟩~⟨us|~⟩)"
    clauses on t : tm, us..k : tm
    | for t : tm => equals (applyAll t []) t
    | for t u : tm, us..k : tm => equals (applyAll t (u :: us)) (applyAll (apply t u) us)
  by
    have total : ∀ (us : List Tm) (t : Tm), ∃ y, applyAll.graph t us y := by
      intro us
      induction us with
      | nil => exact fun t => ⟨_, .clause_1 t trivial⟩
      | cons u us ih =>
        intro t
        obtain ⟨y, h⟩ := ih (Tm.app t u)
        exact ⟨y, .clause_2 t trivial u trivial us (fun _ _ => trivial) _ h⟩
    have unique : ∀ (us : List Tm) (t y y' : Tm), applyAll.graph t us y → applyAll.graph t us y' → y = y' := by
      intro us
      induction us with
      | nil => intro t y y' h h'; cases h; cases h'; rfl
      | cons u us ih => intro t y y' h h'; cases h; cases h'; exact ih _ _ _ ‹_› ‹_›
    exact ⟨fun t us => unique us t, fun t _ u _ us _ => total _ _, fun t _ u _ us _ => total _ _⟩

-- Mutually inductive predicates.
definition parity
  define evenTerm noun "even term" t
    clauses on t : tm
    | for X : name => evenTerm (constant X)
    | for t u : tm => evenTerm (apply t u) if oddTerm t
  define oddTerm noun "odd term" t
    clauses on t : tm
    | for t u : tm => oddTerm (apply t u) if both (evenTerm t) (small u)

definition large
  define large for t : tm => adjective "large" t := isNot t small

-- A definition whose obligation is assumed: every use of it inherits the hypothesis.
definition least
  assume unique : thereIs (suchThat tm (fun t => forEvery u : tm, equals t u))
  define least the "least term" := the (suchThat tm (fun t => forEvery u : tm, equals t u))
  by
    obtain ⟨x, h⟩ := unique
    exact ⟨x, h, fun y hy => (h.2 y trivial).symm⟩
