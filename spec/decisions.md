# Open decisions

Each decision has its own section, so they can be worked on independently. The open ones come first, in the suggested order; the decided ones are at the end. Write the answer under **Decision**; add comments anywhere. Recommendations are Claude's and decide nothing. Once decided, a decision moves into [spec.md](spec.md).

| | Decision | Depends on | Status |
|---|---|---|---|
| D1 | Phrasings and sentence form | D11 | open |
| D2 | Object-language variables | | open |
| D3 | Output targets | | open |
| D4 | Meaning of "linguistically productive" | | open |
| D5 | Contents and import of `.gbby` | D4 | open |
| D6 | Forward references | D5 | open |
| D7 | What counts as ambiguous | D11 | open |
| D8 | Evidence of unambiguity | D11 | open |
| D12 | Presuppositions across "or" and "if and only if" | | open |
| D13 | Unmet presuppositions | D8 | open |
| D10 | PoC coverage | | decided: A |
| D11 | Source language | | decided: C |
| D9 | Theorem prover | D8 | decided: B (Lean) |

## D1. Phrasings and sentence form

Proposed definition: *two texts are essentially equivalent when their parse trees differ only in the names of the phrasings used.* Each construct has one meaning and a fixed list of named phrasings, such as "if P, then Q" and "Q if P". The source can name one, as in `implies.qIf P Q`; otherwise, as in `implies P Q`, the default is used.

1. Is that the definition?
2. Are phrasings listed per grammar rule, or per whole statement?
3. Can an MPL definition declare phrasings of its own, such as "injective" and "one-to-one"?
4. When the prose is ambiguous, does Gubby only report the readings, each as an unambiguous paraphrase, or pick another phrasing itself?
5. How does the source control how sentences combine: merging ("$T$ is a closed type" for "$T$ is a type. $T$ is closed."), pronouns, and sentence breaks? By explicit constructs, by rules that Gubby applies, or by rules that the source can override? Phrasings alone do not prevent stiff prose.

**Recommendation:** yes; per grammar rule; yes; report only; rules that the source can override.

**Decision:**

## D2. Object-language variables

The section is mathematics about syntax. In "for a variable $x$, the product $∀x:T,~U$", $x$ stands for a variable of the language described; it is not itself bound by $∀$ in MPL. How does MPL represent such expressions?

- **A.** Object-language expressions are a separate kind of formula, with binding of their own.
- **B.** They are ordinary notation, whose binding MPL does not know of.

B is simpler, but MPL then cannot check scoping inside the quoted expressions.

**Recommendation:** try the product, substitution and free-variables entries by hand under both before deciding.

**Decision:** 

## D3. Output targets

What does Gubby compile to? The PoC's section is Markdown with LaTeX formulas, built to HTML; the encyclopedia produces no PDF.

- **A.** LaTeX only. The encyclopedia's build would have to change.
- **B.** Markdown in the encyclopedia's source format, which its existing build turns into HTML.
- **C.** HTML directly.
- **D.** LaTeX, and one of B or C.

**Recommendation:** B for the PoC, LaTeX later.

**Decision:**

## D4. Meaning of "linguistically productive"

The spec exports a block only if it is linguistically productive, without defining the term.

Given D11, a definition declares what it adds explicitly, so Gubby does not extract it from prose.

- **A.** The block adds a word, notation or phrasing that later blocks can use.
- **B.** A, and also blocks that state results which later blocks can cite.

**Recommendation:** A, with citation of results as a separate notion if it is needed.

**Decision:**

## D5. Contents and import of `.gbby`

1. **What does it hold?** Candidates: new MPL constructs, the grammar rules of their prose, types, meanings (DRSs), phrasings, and the proof objects themselves.
2. **What is checked on import?** Two files can each be fine alone and clash together, by giving one phrase or notation two meanings. Reject the import; or report a clash only where a block's prose becomes ambiguous.

**Recommendation:** all of the candidates; report a clash where a block's prose becomes ambiguous.

**Decision:**

## D6. Forward references

In the PoC's section, 49 of 137 entries link to a later entry, 21 of them inside the quoted definition. Processing blocks in order cannot resolve these.

- **A.** Require definition before use, and reorder or rewrite the section.
- **B.** Let a term's grammar and type be declared ahead of its definition.
- **C.** Read all definitions' grammar first, then parse the blocks.

B and C need a rule on circular definitions.

**Recommendation:** B.

**Decision:**

## D7. What counts as ambiguous

This is about the generated prose (D11).

1. **When are two parses the same reading?** Same tree; same DRS after normalization; or logically equivalent (undecidable in general).
2. **What may rule a reading out?** Only coarse, mutually exclusive types; or also deeper facts, such as "x is prime".
3. **What if a reading cannot be ruled out within the resource bound?** Reject the block, so that the LLM picks another phrasing; or accept it with a warning.
4. **Are quantifier scope and pronouns settled by fixed rules?** For example, scope in surface order, and exactly one accessible antecedent of the right type. A fixed rule makes a block formally unambiguous even if a reader does not know the rule.

**Recommendation:** same DRS after normalization; coarse types only, with deeper facts becoming obligations on the chosen reading; reject; fixed rules.

**Decision:**

## D8. Evidence of unambiguity

The prose generated from a block is unambiguous if the intended reading, the one in the MPL source, is its only reading. That needs a proof that no other reading exists, so Gubby needs a grammar of the prose as well as of MPL. Where does the proof come from?

- **A.** Verify a parser of the prose once: prove that it returns every valid reading.
- **B.** Check each block: untrusted code proposes a chart of all possible constituents, and the kernel checks that the chart is complete and that only the intended reading survives.

A costs more before the first result. B lets the parser change without new proofs, but every block carries a larger check.

**Recommendation:** B.

**Decision:**

## D12. Presuppositions across "or" and "if and only if"

Ganesalingam gives no rule for "or", and uses "if and only if" without saying what its sides may assume. May one side rely on the other to meet a presupposition, such as $x ≠ 0$ for $1/x$?

- **A.** Neither may. "$x = 0$ or $1/x > 0$" is then rejected unless $x ≠ 0$ is already known.
- **B.** The right side of "or" may assume that the left side is false; the sides of "if and only if" may assume nothing.
- **C.** B, and each side of "if and only if" may assume the other. "$x ≠ 0$ if and only if $1/x$ exists" is then accepted.

**Recommendation:** B. Rule M10 of [theory.pdf](theory/theory.pdf) states it.

**Decision:**

## D13. Unmet presuppositions

What does a sentence mean if one of its presuppositions fails, as in "$1/0 > 0$"?

- **A.** It is false.
- **B.** It is neither true nor false.
- **C.** It has no meaning until the presupposition is proved: Gubby records an obligation, and the sentence counts as established only once that is met.

**Recommendation:** C. It keeps the logic two-valued and suits a theorem prover. Rules M5 and M10 of [theory.pdf](theory/theory.pdf) state it. Whether a block may be exported while an obligation is open is then a further question.

**Decision:**

## D10. PoC coverage

Must every sentence of the Type Theory section be written in MPL constructs, or only part of it?

Ganesalingam's theory covers only the "formal mode". Of the section's 137 entries, 62 have a quoted (`>`) definition, holding about a third of the words; 48 of those have a line that opens with "For …". Other prose includes history and motivation ("Girard found it in 1972").

- **A.** Quoted definitions only; other prose passes through, visibly marked as unchecked.
- **B.** Every sentence is in MPL constructs; prose that cannot be expressed is rewritten or dropped.
- **C.** A, then extended to selected prose.

**Recommendation:** A.

**Decision:** A

Given D11, the other prose goes in an explicit raw-text block, which Gubby copies to the output and marks as unchecked.

## D11. Source language

What does the author write?

- **A.** A LaTeX subset.
- **B.** A prose-like DSL with LaTeX formulas and explicit links to defined terms, such as `[[term]]`. The PoC source is already close to this, and the links remove some ambiguity.
- **C.** A structured DSL that does not read as prose.

**Recommendation:** C. (It was B, on the assumption that a human writes and reads the source.)

**Decision:** C. The LLM writes MPL, and the human mostly observes what it compiles to; C is the most compact representation.

Consequences:

- Gubby checks MPL and generates prose from it, rather than parsing prose that an author wrote. The description of Gubby in spec.md has to change to match.
- MPL source has one reading by design. The generated prose may not, and it is all that the human sees, so the unambiguity check applies to the prose (D8, D7).
- Risk: stiff prose. Test it before building anything: an LLM writes about ten entries of the PoC in a draft of the DSL, and they are rendered by hand (D1).

## D9. Theorem prover

- **A. Rocq.** Its kernel includes `vm_compute`, which suits large checks by computation.
- **B. Lean.** It has better tools for custom syntax. Its fast evaluation, `native_decide`, adds the compiler to what must be trusted.

If D8 is B, the speed of checking inside the kernel matters more.

**Recommendation:** Rocq, after timing one realistic chart check in both. (Changed to Lean on the terms below.)

**Decision:** B, Lean.

- Anything exported to `.gbby` is checked by Lean's kernel, without `native_decide`, so Lean's compiler is not trusted. `native_decide` is allowed only for quick feedback while drafting.
- If kernel checking is too slow, make the check cheaper, for example with a more detailed certificate, before trusting the compiler. Its speed has not been measured yet.
- The theorem is about the exact prose that Gubby outputs, so the part of Gubby that generates prose is not trusted either.
- The prototype is written in Lean from the start.
