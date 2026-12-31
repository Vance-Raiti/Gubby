# Gubby

Gubby is a productive language mechanized in Lean for writing typeset mathematics, created with the goal of facilitating LLM generation of human-readable and provably correct mathematical prose at scale.

Gubby is a Lean 4 library that implements the theory of mechanized productive language (MPL Theory) given in [theory.pdf](mpl-theory/theory.pdf), which is built from the other files in [mpl-theory/](mpl-theory/).

## The language

- Gubby is a structured domain-specific language that both compiles to Lean objects and renders to mathematical prose.
- Gubby's constructs are custom Lean syntax. A Gubby text is a Lean file that imports Gubby.
- Each Gubby construct expresses a meaning that MPL Theory defines, given by its mechanization in Lean.
- Gubby gives the phrasings of its built-in constructs, and the term forms, in its own source. Only humans add them. An LLM may propose them, in a file that is not part of Gubby, and they become part of Gubby when a human has approved them.
- Gubby puts each condition of a list of conditions on a line of its own.
- A clause about a form opens with the form, as in "**In the product $∀x:U,~V$**, the immediate subterms are $U, V$".
- Gubby marks each formula in prose with a macro, which the document that includes the `.tex` may redefine.
- Gubby prints the parentheses, which the source does not give. An operator inside an operand of another operator is put in parentheses, unless a convention of associativity (S8) gives the grouping. With "Arrow is right-associative", $T \to (U \to V)$ is printed as $T \to U \to V$, and $(T \to U) \to V$ keeps its parentheses.
  - An operator is a notation for a term that has an operand at its beginning or end, such as $T \to U$, $A + B$, $\neg A$ and $t~u$.
  - A binder, such as $∀x:T,~U$, is put in parentheses inside an operand of an operator, as in $(∀x:T,~U) \to V$. Its own parts need none, as in $∀x:T,~U \to V$.
  - A notation for a statement, such as $t : T$, is not an operator, so $t : T \to U$ needs none.
  - A notation with its own brackets, such as $(t~u)$ or $E[\Gamma]$, never gets more.

## Compilation

- Gubby implements MPL Theory, except that:
  - it does not check that a rendering is correct (F4), and so does not check that prose is unambiguous;
  - it does not combine renderings (F5), so each statement is rendered separately;
  - it does not parse prose (P1-P12), so inferential types (S6), coercions (S7) and conventions (S8) have no effect on parses. Their statements are rendered and add their obligations.
- Gubby accepts or rejects each outermost block as a whole, and a result together with its proof.
- For each block, Gubby checks a proof of each obligation with Lean, and rejects the block if any obligation has none. It first tries fixed automation. Where that fails, the source gives the proof, as a Lean term or tactics.
- Any obligation may be taken as a hypothesis instead, if the author does not want to show a proof.
- Gubby rejects a block that depends on `sorry`, or on an axiom that comes neither from Lean itself nor from a system block.
- Gubby rejects a block in which a variable is introduced and then not used. In a definition, an occurrence in the phrase that is defined is not a use, except in a clause of a definition by clauses. An occurrence where another variable is introduced is a use if that variable is used. A variable that a form introduces, such as $x$ in "in the product $∀x:U,~V$", is exempt.
- Gubby rejects a block in which a variable of a "for every" or a "there is" occurs exactly once in its scope, if Gubby has a phrasing that says the same without the variable, as "every type is closed" does for "for every type $T$, $T$ is closed". The variables that open a definition, as in "For a type $T$, …", and the variables that a formula introduces, such as $p$ in "a closed term $p : ⊥$", are exempt.
- When a block is accepted, Gubby adds it, with its hypotheses, to the Lean environment, so that files that import it can use it.
- Gubby exports accepted blocks to `.tex`, each annotated with its kind and any hypotheses used, in an order that is listed separately from the source.

## Proof of concept

- The quoted text of the [Type Theory section](https://github.com/Vance-Raiti/polymathematics-textbook/tree/314b9981a1b4fa7026b52ca0c30917b57c6762c3/srcs/01-type-theory) of the Polymathematics Encyclopedia is ported to Gubby.
- All quoted passages should be ported: blockers to this should be dealt with as they come up.
- The entry on consistency is reworded as "A type theory $S$ is consistent if there is no closed term $p : ⊥$ of $S$, and inconsistent if there is a closed term $p : ⊥$ of $S$."
- The entries on implication, conjunction, disjunction, negation, equivalence, universal quantification, existential quantification and equality say "the" before the defined term, as in "the implication $A \to B$ is the proposition that …".
- The entry on universal quantification says "$P$ holds of every value $x$ of $T$" in place of "$P$ holds of every value of $T$", and the entry on existential quantification says "$P$ holds of some value $x$ of $T$" in place of "$P$ holds of some value of $T$".
- The entry on the typing judgment says "is the claim that $t$ has the type $T$ in $E[\Gamma]$".
- The entry on equality opens with "For values $t$ and $u$ of the same type" in place of "For a type $A$ and values $t$ and $u$ of $A$".
- In the entry on strictly positive occurrence, clause 2 opens with "For $j \in \{1, …, k\}$ and a type $T$ that converts to $(X_j~t_1 … t_q)$", and clause 3 with "For a type $T$ that converts to the product $∀x:U,~V$".
- The entry on propositional extensionality has $(P \leftrightarrow Q) \to (P = Q)$, and the entry on strong elimination has $∀P:\mathrm{Prop} \to \mathrm{Prop},~∀X:\mathrm{Prop},~(P~X) \to (\mathrm{exProp}~P)$.
- $E[\Gamma]$ has an entry of its own, named "$E[\Gamma]$", which is shown before the entry on the typing judgment. It says "For a global environment $E$ and a context $\Gamma$, $E[\Gamma]$ is the pair of $E$ and $\Gamma$."
