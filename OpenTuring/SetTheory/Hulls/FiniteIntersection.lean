module
public import OpenTuring.SetTheory.Hulls.FiniteExtension

/-! A definable family closed under binary intersection has a least
member below any internally finite member.  The proof uses internal finite
iteration, rather than an arbitrary-intersection closure assumption. -/
@[expose] public section

namespace OpenTuring.SetTheory.Hulls

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def intersectionCore (initial : V) (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) : V :=
  sep initial (fun point => ∀ Q, P Q → point ∈ Q) (by let _ := defined; definability)

theorem mem_intersectionCore (initial : V) (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) (point : V) :
    point ∈ intersectionCore initial P defined ↔ point ∈ initial ∧ ∀ Q, P Q → point ∈ Q := mem_sep_iff

theorem intersectionCore_spec {initial : V} (finite : InternallyFinite initial)
    (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) (initialGood : P initial)
    (intersect : ∀ A B, P A → P B → P (A ∩ B)) :
    P (intersectionCore initial P defined) ∧ ∀ Q, P Q → intersectionCore initial P defined ⊆ Q := by
  classical
  let core := intersectionCore initial P defined
  have least : ∀ Q, P Q → core ⊆ Q :=
    fun Q good point member => ((mem_intersectionCore initial P defined point).mp member).2 Q good
  let State (Q : V) := P Q ∧ Q ⊆ initial
  have stateDefined : ℒₛₑₜ-predicate[V] State := by
    let _ := defined
    unfold State
    definability
  let Covers (Q point : V) := point ∈ core ∨ point ∉ Q
  have coversDefined : ℒₛₑₜ-relation[V] Covers := by unfold Covers; definability
  have ready : ∀ point ∈ initial, ∀ Q, State Q →
      ∃ next, State next ∧ next ⊆ Q ∧ Covers next point := by
    intro point pointIn Q good
    by_cases inCore : point ∈ core
    · exact ⟨Q, good, subset_refl Q, Or.inl inCore⟩
    have missing : ∃ R, P R ∧ point ∉ R := by
      by_contra none
      apply inCore
      apply (mem_intersectionCore initial P defined point).mpr
      refine ⟨pointIn, ?_⟩
      intro R rGood
      by_contra absent
      exact none ⟨R, rGood, absent⟩
    obtain ⟨R, rGood, absent⟩ := missing
    refine ⟨Q ∩ R, ⟨intersect Q R good.1 rGood,
      fun x member => good.2 x (mem_inter_iff.mp member).1⟩,
      fun x member => (mem_inter_iff.mp member).1, Or.inr ?_⟩
    exact fun member => absent (mem_inter_iff.mp member).2
  obtain ⟨Q, good, _, covers⟩ := finite_extension finite State stateDefined
    (fun first second : V => second ⊆ first) (by definability)
    (fun _ => subset_refl _) (fun one two => subset_trans two one)
    Covers coversDefined
    (fun included covered => covered.elim Or.inl (fun absent => Or.inr (fun member => absent (included _ member))))
    ready initial ⟨initialGood, subset_refl initial⟩
  have same : Q = core := SetTheory.subset_antisymm
    (fun point member => (covers point (good.2 point member)).resolve_right (fun absent => absent member))
    (least Q good.1)
  have result : P core := by
    rw [← same]
    exact good.1
  exact ⟨result, least⟩

end OpenTuring.SetTheory.Hulls
