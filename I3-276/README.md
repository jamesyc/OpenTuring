# I3-276

A deterministic binary Turing machine with 276 working states and a separate
halt label. It starts in state 0 on an all-zero tape infinite in both directions.
Lean checks all 552 transition rows and the 106,890-step startup to the
proof-search scheduler.

If ZFC + I3 is consistent, the machine runs forever and ZFC + I3 cannot prove its
nonhalting. If ZFC + I3 is arithmetically Σ₁-sound, it can prove neither halting
nor nonhalting. The halting sentence describes the exact table in every model of
ZFC + I3, including models with nonstandard natural numbers.

- [Transition table](data/i3-276.tm) and [decoded register graph](data/source.json)
- [Standalone Challenge](formalization/Challenge.lean) and [Lean Solution](formalization/Solution.lean)
- [Paper (PDF)](paper/i3-276.pdf) and [TeX source](paper/i3-276.tex)
- [Reproduction](docs/reproduction.md), [provenance](docs/provenance.md), and [Palomar metadata](formalization/formalization.yaml)

## Lean proof layout

- [Machine](formalization/I3_276/Machine) checks the literal startup and 11,130 decoder addresses. The finite checks verify each address's header and branch destinations. General trace lemmas handle arbitrary unread tape, padding, and register contents.
- [Search](formalization/I3_276/Search) obtains source instructions from the decoder and checks three structured program layouts. The standard simulation proves that the layout implements the scheduler.
- [Calibration](formalization/I3_276/Calibration) reuses the same layouts inside models of arithmetic, including models with nonstandard natural numbers.
- [Calculus](formalization/I3_276/Calculus) and [Proof](formalization/I3_276/Proof) connect the scheduler's search to refutations of ZFC + I3 and identify the literal halting sentence.

The proof uses [OpenTuring](../OpenTuring/) and [Foundation](../Vendor/Foundation/).
The [Lake manifest](formalization/lake-manifest.json) pins Mathlib and its dependencies.
