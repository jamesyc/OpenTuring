module
import OpenTuring.Arithmetic.Interpretation.DirectReading

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.FirstOrder OpenTuring.Arithmetic.Interpretation

example {H : Language} {P : DirectTemplates H ℒₒᵣ} {W A : Type*}
    [Tarski.Structure H W] [ORingStructure A] (R : P.ModelReading W A) (marker : W) :
    DomainReads (ofDirect P) marker (directPoints R marker).symm :=
  domainReads_of_direct R marker

example {H G K : Language} [H.Eq] [G.Eq] [K.Eq] {T : Theory H} [𝗘𝗤 _ ⪯ T]
    {U : Theory G} [𝗘𝗤 _ ⪯ U] (π : DirectTranslation T G) (ρ : DirectTranslation U K)
    (axioms : ∀ p ∈ U, T ⊢ π.translate p) (p : Sentence K) (M : Type*)
    [Tarski.Structure H M] [Nonempty M] [Tarski.Structure.Eq H M] [M↓[H] ⊧* T] :
    M↓[H] ⊧ (π.comp ρ axioms).translate p ↔ M↓[H] ⊧ π.translate (ρ.translate p) :=
  π.comp_translate_iff ρ axioms p
