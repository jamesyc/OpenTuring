module
import OpenTuring.Theory.NF.FiniteAxioms.FixedAxiomInternalization
import OpenTuring.Theory.NF.FiniteAxioms.InternalIterates
import OpenTuring.Theory.NF.FiniteAxioms.BooleanDerivations
import OpenTuring.Theory.NF.FiniteAxioms.QuantifierDerivations

/-! The finite pure-NF proof route remains usable without the optional CS
axiom, its quotient-model construction, or the ZF theory. -/
set_option warningAsError true

assert_not_imported OpenTuring.SetTheory.Cantorian.Basic OpenTuring.SetTheory.Cantorian.Sentence
assert_not_imported OpenTuring.SetTheory.Cantorian.Extension OpenTuring.Theory.NF.CantorianSets
assert_not_imported OpenTuring.Theory.NF.FiniteAxioms.Cantorian
assert_not_imported OpenTuring.Theory.NF.FiniteAxioms.Interpretation OpenTuring.Theory.ZF.Axioms

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.Theory.NF OpenTuring.Theory.NF.FiniteAxioms
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

example (certificate : AxiomCertificate) (fixed : FixedAxiomDerivations.isFixed certificate = true) :
    coreTheory.Proof (translate (FixedAxiomDerivations.sourceSentence certificate
      (FixedAxiomDerivations.check_of_fixed certificate fixed))) :=
  FixedAxiomDerivations.compile certificate fixed

noncomputable example {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (t u : Bootstrapping.Term V language) :
    coreTheory.internalize V ⊢!
      (⌜CoreDerivations.extensionalityBody⌝ : Bootstrapping.Semiformula V language 2).subst ![t,u] :=
  FixedAxiomInternalization.extensionality t u

example {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (count : V) (t u : Bootstrapping.Term V language) :
    coreTheory.internalize V ⊢
      InternalTerms.equal (InternalTerms.raise count t) (InternalTerms.raise count u) 🡘
      InternalTerms.equal t u :=
  InternalTerms.raise_equal count t u

example {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (count : V) (r t u : Bootstrapping.Term V language) :
    coreTheory.internalize V ⊢
      InternalTerms.member (InternalTerms.pair (InternalTerms.raise count t) (InternalTerms.raise count u))
        (InternalTerms.relationIterate count r) 🡘
      InternalTerms.member (InternalTerms.pair t u) r :=
  InternalTerms.relation_iterate_pair count r t u
