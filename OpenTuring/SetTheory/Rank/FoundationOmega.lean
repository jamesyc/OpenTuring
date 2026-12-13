module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleStages

/-! The least nonzero limit ordinal is expressible by bounded quantifiers. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Rank

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes

def leastLimitDef : SetTheorySemisentence 1 :=
  “x. (∃ i ∈ x, i = i) ∧ (∀ i ∈ x, ∃ j ∈ x, i ∈ j) ∧
    (∀ i ∈ x, (∃ j ∈ i, j = j) → ∃ j ∈ i, ∀ k ∈ i, k = j ∨ k ∈ j)”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def LeastLimit (x : V) : Prop :=
  (∃ i, i ∈ x) ∧ (∀ i ∈ x, ∃ j ∈ x, i ∈ j) ∧
    (∀ i ∈ x, (∃ j, j ∈ i) → ∃ j ∈ i, ∀ k ∈ i, k = j ∨ k ∈ j)

private theorem nat_zero_or_succ {x : V} (natural : x ∈ (ω : V)) :
    x = 0 ∨ ∃ y ∈ (ω : V), x = succ y := by
  apply naturalNumber_induction (P := fun x : V => x = 0 ∨ ∃ y ∈ (ω : V), x = succ y)
    (by definability) (.inl rfl) (fun y hy _ => .inr ⟨y, hy, rfl⟩) x natural

private theorem omega_leastLimit : LeastLimit (ω : V) := by
  refine ⟨⟨0, zero_mem_ω⟩, fun i hi => ⟨succ i, ω_succ_closed hi, mem_succ_self _⟩, ?_⟩
  intro i hi nonempty
  rcases nat_zero_or_succ hi with zero | ⟨j, _, rfl⟩
  · obtain ⟨k, hk⟩ := nonempty
    simp [zero, zero_def] at hk
  · exact ⟨j, mem_succ_self _, fun k hk => mem_succ_iff.mp hk⟩

private theorem leastLimit_eq_omega {x : V} (ord : IsOrdinal x) (limit : LeastLimit x) :
    x = (ω : V) := by
  let : IsOrdinal x := ord
  rcases IsOrdinal.mem_trichotomy (α := x) (β := (ω : V)) with below | same | above
  · rcases nat_zero_or_succ below with zero | ⟨j, _, rfl⟩
    · obtain ⟨k, hk⟩ := limit.1
      simp [zero, zero_def] at hk
    · obtain ⟨k, hk, earlier⟩ := limit.2.1 j (mem_succ_self _)
      rcases mem_succ_iff.mp hk with same | reverse
      · exact (mem_irrefl j (same ▸ earlier)).elim
      · exact (mem_asymm earlier reverse).elim
  · exact same
  · obtain ⟨j, hj, greatest⟩ := limit.2.2 (ω : V) above ⟨0, zero_mem_ω⟩
    rcases greatest (succ j) (ω_succ_closed hj) with same | reverse
    · exact (mem_irrefl (succ j) ((congrArg (fun z : V => z ∈ succ j) same).mpr (mem_succ_self j))).elim
    · exact (mem_asymm (mem_succ_self j) reverse).elim

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem leastLimit_stage_read {S : V} (transitive : IsTransitive S) (x : StagePoint S) :
    leastLimitDef.Evalb ![x] ↔ LeastLimit x.val := by
  simp [leastLimitDef, LeastLimit]
  constructor
  · rintro ⟨⟨i, _, hi⟩, goes, largest⟩
    refine ⟨⟨i, hi⟩, fun j hj => ?_, fun j hj i hi => ?_⟩
    · obtain ⟨k, _, hk, next⟩ := goes j (transitive.transitive _ x.property _ hj) hj
      exact ⟨k, hk, next⟩
    · have jS := transitive.transitive _ x.property _ hj
      obtain ⟨k, _, hk, top⟩ := largest j jS hj i (transitive.transitive _ jS _ hi) hi
      exact ⟨k, hk, fun l hl => top l (transitive.transitive _ jS _ hl) hl⟩
  · rintro ⟨⟨i, hi⟩, goes, largest⟩
    refine ⟨⟨i, transitive.transitive _ x.property _ hi, hi⟩, fun j _ hj => ?_, fun j jS hj i _ hi => ?_⟩
    · obtain ⟨k, hk, next⟩ := goes j hj
      exact ⟨k, transitive.transitive _ x.property _ hk, hk, next⟩
    · obtain ⟨k, hk, top⟩ := largest j hj i hi
      exact ⟨k, transitive.transitive _ jS _ hk, hk, fun l _ hl => top l hl⟩

theorem leastLimit_stage_iff {S : V} (transitive : IsTransitive S) (x : StagePoint S)
    (ord : IsOrdinal x.val) : leastLimitDef.Evalb ![x] ↔ x.val = (ω : V) :=
  (leastLimit_stage_read transitive x).trans ⟨leastLimit_eq_omega ord, fun eq => eq.symm ▸ omega_leastLimit⟩

end OpenTuring.SetTheory.Rank
