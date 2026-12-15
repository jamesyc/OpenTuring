module
public import OpenTuring.SetTheory.Supported.Retained

/-! Proper-level extensionality of retained preobjects. Equal alternate
extensions recover their source; a mixed equality would be one inverse
step and is excluded by the parity of actual terminating chains. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem retained_extensionality {order : DefinableGlobalWellOrder V}
    {pool types books decoders height first second level : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (levelIn : level ∈ pool) (proper : level ≠ 0)
    (codes : ∀ beta ∈ height, beta ≠ 0 → value books beta ⊆ pool)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (one : Retained pool types books decoders height first)
    (two : Retained pool types books decoders height second)
    (same : objectExtension pool books decoders first level = objectExtension pool books decoders second level) :
    first = second := by
  have functional : Recursion.FiniteInverseChains.Functional (Inverse pool types books decoders height) :=
    inverse_functional closed heightIn codes decoding
  by_cases empty : objectExtension pool books decoders first level = ∅
  · have oneEmpty := (objectExtension_empty_iff closed heightIn levelIn proper codes decoding one.1).mp empty
    have twoEmpty := (objectExtension_empty_iff closed heightIn levelIn proper codes decoding two.1).mp (same.symm.trans empty)
    exact oneEmpty.trans twoEmpty.symm
  have firstPopulated : kpair.π₂ first ≠ ∅ := by
    intro contentsEmpty
    apply empty
    rw [one.1.contents_empty_iff.mp contentsEmpty, objectExtension_empty]
  have secondPopulated : kpair.π₂ second ≠ ∅ := by
    intro contentsEmpty
    apply empty
    rw [same, two.1.contents_empty_iff.mp contentsEmpty, objectExtension_empty]
  have firstTyped := one.1.2.2 firstPopulated
  have secondTyped := two.1.2.2 secondPopulated
  by_cases firstDistinguished : level = kpair.π₁ first
  · have firstExtension : objectExtension pool books decoders first level = kpair.π₂ first := by
      rw [firstDistinguished, objectExtension_distinguished]
    by_cases secondDistinguished : level = kpair.π₁ second
    · have secondExtension : objectExtension pool books decoders second level = kpair.π₂ second := by
        rw [secondDistinguished, objectExtension_distinguished]
      have levels := firstDistinguished.symm.trans secondDistinguished
      have contents := firstExtension.symm.trans (same.trans secondExtension)
      rw [one.1.1, two.1.1, levels, contents]
    · have specification := firstExtension.symm.trans
        (same.trans (objectExtension_alternate secondDistinguished proper))
      have step : Inverse pool types books decoders height first second := by
        refine ⟨one.1, two.1, firstDistinguished ▸ proper, firstPopulated, secondPopulated, ?_, ?_⟩
        · intro equal
          exact secondDistinguished (firstDistinguished.trans equal.symm)
        · simpa only [firstDistinguished] using specification
      exact (one.not_inverse functional two step).elim
  · by_cases secondDistinguished : level = kpair.π₁ second
    · have secondExtension : objectExtension pool books decoders second level = kpair.π₂ second := by
        rw [secondDistinguished, objectExtension_distinguished]
      have specification := secondExtension.symm.trans
        (same.symm.trans (objectExtension_alternate firstDistinguished proper))
      have step : Inverse pool types books decoders height second first := by
        refine ⟨two.1, one.1, secondDistinguished ▸ proper, secondPopulated, firstPopulated, ?_, ?_⟩
        · intro equal
          exact firstDistinguished (secondDistinguished.trans equal.symm)
        · simpa only [secondDistinguished] using specification
      exact (two.not_inverse functional one step).elim
    · have oneExtension := objectExtension_alternate (pool := pool) (books := books) (decoders := decoders)
        firstDistinguished proper
      have twoExtension := objectExtension_alternate (pool := pool) (books := books) (decoders := decoders)
        secondDistinguished proper
      have sameAlternates := oneExtension.symm.trans (same.trans twoExtension)
      obtain ⟨object, objectIn⟩ := ne_empty_iff_isNonempty.mp empty
      have levels := alternate_type_unique closed (oneExtension ▸ objectIn) (twoExtension ▸ (same ▸ objectIn))
      have contents : kpair.π₂ first = kpair.π₂ second := by
        apply alternate_injective closed (closed.transitive.transitive _ heightIn _ firstTyped.1) levelIn
          (codes _ firstTyped.1) (decoding _ firstTyped.1) firstTyped.2
          (by simpa only [levels] using secondTyped.2)
        simpa only [levels] using sameAlternates
      rw [one.1.1, two.1.1, levels, contents]

end OpenTuring.SetTheory.Supported
