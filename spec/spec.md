# Gubby

Gubby is a productive language mechanized in Lean for writing typeset mathematics, created with the goal of facilitating LLM generation of human-readable and provably correct mathematical prose at scale.

Gubby is a Lean 4 library that implements the theory of mechanized productive language (MPL Theory) given in [theory.pdf](mpl-theory/theory.pdf), which is built from the other files in [mpl-theory/](mpl-theory/).

## The language

- Gubby is a structured domain-specific language that both compiles to Lean objects and renders to mathematical prose.
- Gubby's constructs are custom Lean syntax. A Gubby text is a Lean file that imports Gubby.
- Each Gubby construct expresses a meaning that MPL Theory defines, given by its mechanization in Lean.
- Gubby gives the phrasings of its built-in constructs, and the term forms, in its own source. Only humans add them.

## Compilation

- Gubby implements MPL Theory, except that:
  - it does not check that a rendering is correct (F4), and so does not check that prose is unambiguous;
  - it does not combine renderings (F5), so each statement is rendered separately.
- Gubby accepts or rejects each outermost block as a whole, and a result together with its proof.
- For each block, Gubby checks a proof of each obligation with Lean, and rejects the block if any obligation has none. It first tries fixed automation. Where that fails, the source gives the proof, as a Lean term or tactics.
- Any obligation may be taken as a hypothesis instead, if the author does not want to show a proof.
- Gubby rejects a block that depends on `sorry`, or on an axiom that comes neither from Lean itself nor from a system block.
- When a block is accepted, Gubby adds it, with its hypotheses, to the Lean environment, so that files that import it can use it.
- Gubby exports accepted blocks to `.tex`, each annotated with its kind and any hypotheses used, in an order that is listed separately from the source.

## Proof of concept

- The quoted text of the [Type Theory section](https://github.com/Vance-Raiti/polymathematics-textbook/tree/314b9981a1b4fa7026b52ca0c30917b57c6762c3/srcs/01-type-theory) of the Polymathematics Encyclopedia is ported to Gubby.
- All quoted passages should be ported: blockers to this should be dealt with as they come up.
- The entry on consistency is reworded as "A type theory $S$ is consistent if there is no closed term $p : ⊥$ of $S$, and inconsistent if there is a closed term $p : ⊥$ of $S$."
