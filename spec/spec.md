# MPL
MPL (mechanized productive language) is a language for human-LLM interactive generation of lingustically productive mathematical text based on the lingustic theory of mathematics presented in Ganesalingam's "Language of Mathematics"

MPL will likely either be a LaTeX subset or a DSL that is compiled to LaTeX

Gubby is the MPL parser, written in a theorem prover language (likely Rocq or Lean) and compiles MPL blocks to proof objects that encode their parse and DSR, which, if unambiguous, are compiled to typeset, and, if linguistically producive, are exported to a .gbby for invocation in other MPL texts.

It's PoC is to port the Polymathematics Encyclopedia (~/polymathematics/textbook) section on Type Theory to MPL
