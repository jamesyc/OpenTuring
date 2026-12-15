# Cantorian sets over a membership relation

This component defines Cantorian sets, strongly Cantorian sets, and the full
Cantorian-sets axiom independently of a base set theory. Its import graph
contains neither NF nor ZF. A caller chooses its membership relation and
supplies only the set operations needed by each lemma.

| Module | Purpose |
| --- | --- |
| [`Basic`](Basic.lean) | Semantic properties and graph lemmas. |
| [`Sentence`](Sentence.lean) | A scoped closed membership sentence and its exact evaluation theorem. |
| [`Extension`](Extension.lean) | Composition with an arbitrary membership theory through `AxiomSet.adjoin`. |

## Internal witnesses

Names below are in `OpenTuring.SetTheory.Cantorian`, except for `Bijection`,
which is in `OpenTuring.SetTheory.Membership`.

| Predicate | Meaning |
| --- | --- |
| `SingletonImage E a image` | The members of `image` are exactly the singleton sets of members of `a`. |
| `SingletonGraph E a graph` | The members of `graph` are exactly the Kuratowski pairs `(x,{x})` for `x ∈ a`. |
| `Bijection E source target graph` | An internal function graph on exactly `source`, with injectivity and range exactly `target`. |
| `IsCantorian E a` | An internal singleton image and an internal bijection from `a` to that image exist. |
| `IsStronglyCantorian E a` | The graph of the singleton map on `a` exists as a set. |
| `Axiom E` | Every Cantorian set is strongly Cantorian. |

All graph witnesses are elements of the membership structure. A Lean function
or external bijection alone is insufficient. Function graphs have no
extraneous members. The definitions impose no well-orderability restriction.
[Definitions](Basic.lean) · [Internal bijections](../Membership/Bijection.lean)

The terminology and full CS statement follow M. Randall Holmes,
*Foundations of Mathematics in Polymorphic Type Theory*, definitions on
printed page 27 and the axiom on printed page 32:
<https://randall-holmes.github.io/Papers/foundations3.pdf>.

## Reused graph operations

`Membership.Bijection` extends the existing `Membership.Injection` record;
it does not duplicate its function, range-bound, or injectivity laws. Both
records now live in [`Membership.Bijection`](../Membership/Bijection.lean),
so cardinal and Cantorian clients share the same graph interface without
importing each other's constructions.

`SingletonGraph.value` needs only pairing. Its function and bijection lemmas
add extensionality; the latter also takes the stated singleton-image witness.
`IsStronglyCantorian.isCantorian` therefore assumes precisely pairing,
extensionality, and existence of that image. [Graph lemmas](Basic.lean)

`Membership.InverseGraph E graph inverse` specifies an actual inverse set
graph. `Bijection.inverse` proves its bijection laws. The theorem
`isCantorian_of_reverseBijection` accepts a bijection from the singleton
image to the original set together with such an inverse graph; it never
assumes that an external inverse is an internal set.
[Inverse graphs](../Membership/Bijection.lean)

## Syntax and arbitrary-base composition

`axiomSentence` is closed and uses the shared membership syntax and scope
proofs. `eval_axiomSentence` proves that its evaluation is exactly `Axiom E`.
Its syntactic bijection subformula reuses `Membership.GraphFormula.bijection`
and its evaluation theorem. [Sentence construction](Sentence.lean)

`withAxiom base` adjoins this one sentence to an arbitrary membership theory.
`assignmentValid_withAxiom_iff` identifies satisfaction of the result with
satisfaction of `base` and `Axiom E`, assuming a nonempty carrier. The base
inclusion, closure, and downward consistency results reuse the generic
extension infrastructure. The module does not choose a base theory.
[Extension](Extension.lean)

The optional NF adapter is [`Theory.NF.CantorianSets`](../../Theory/NF/CantorianSets.lean).
Pure-NF constructions of singleton images and inverse graphs live in
[`Theory.NF.Cantorian`](../../Theory/NF/Cantorian.lean) and
[`Theory.NF.Graphs`](../../Theory/NF/Graphs.lean); those constructions do not
assume the full CS axiom.

## Reproduction

```sh
lake build +OpenTuring.SetTheory.Cantorian.Extension
lake env lean .github/tests/SetTheory/Cantorian.lean
lake env lean .github/tests/Integration/SourceInterfaceAssumptions.lean
```

The [generic consumer](../../../.github/tests/SetTheory/Cantorian.lean)
rejects NF, ZF, cardinal-minimization, and Foundation imports. It checks
arbitrary-base extension semantics, graph lookup, inverse bijections, and
consistency descent. The exact audit checks that the graph lookup and
inverse-bijection theorems use no Lean axioms; sentence evaluation uses only
`propext`, `Classical.choice`, and `Quot.sound`.
