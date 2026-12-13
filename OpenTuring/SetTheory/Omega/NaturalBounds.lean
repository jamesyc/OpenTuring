module
public import Init.Data.Function
public import Foundation.FirstOrder.SetTheory.Basic.Model
public import Foundation.FirstOrder.SetTheory.Ordinal

@[expose] public section
namespace OpenTuring.OmegaInterpretation

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem common_nat_bound (a b : V) (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    ∃ n ∈ (ω : V), a ⊆ n ∧ b ⊆ n := by
  let x : Ordinal V := (IsOrdinal.of_mem ha).toOrdinal
  let y : Ordinal V := (IsOrdinal.of_mem hb).toOrdinal
  rcases le_total x y with first | second
  · exact ⟨b, hb, first, subset_refl _⟩
  · exact ⟨a, ha, subset_refl _, second⟩

theorem avoid_nat_label (x : V) :
    ∃ n ∈ (ω : V), ∀ i ∈ (ω : V), i ∉ n → x ≠ i := by
  by_cases natural : x ∈ (ω : V)
  · refine ⟨succ x, ω_succ_closed natural, fun i _ gone eq => ?_⟩
    exact gone (eq ▸ mem_succ_self x)
  · exact ⟨0, zero_mem_ω, fun i hi _ same => natural (same.symm ▸ hi)⟩

theorem ofNat_mem_of_lt {m n : Nat} (before : m < n) : (m : V) ∈ (n : V) := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rw [num_succ_def]
    rcases Nat.lt_succ_iff_lt_or_eq.mp before with smaller | rfl
    · exact mem_succ_iff.mpr (.inr (ih smaller))
    · exact mem_succ_self _

theorem ofNat_injective : Function.Injective (SetTheory.ofNat : Nat → V) := by
  intro m n equal
  rcases lt_trichotomy m n with smaller | same | larger
  · have mem := ofNat_mem_of_lt (V := V) smaller
    rw [← show (m : V) = (n : V) from equal] at mem
    exact (mem_irrefl _ mem).elim
  · exact same
  · have mem := ofNat_mem_of_lt (V := V) larger
    rw [show (m : V) = (n : V) from equal] at mem
    exact (mem_irrefl _ mem).elim

theorem mem_ofNat_iff {n : Nat} {i : V} :
    i ∈ (n : V) ↔ ∃ k : Fin n, (k.val : V) = i := by
  constructor
  · induction n with
    | zero => simp [zero_def]
    | succ n ih =>
      rw [num_succ_def]
      intro member
      rcases mem_succ_iff.mp member with rfl | earlier
      · exact ⟨Fin.last n, rfl⟩
      · obtain ⟨j, same⟩ := ih earlier
        exact ⟨j.castSucc, same⟩
  · rintro ⟨k, rfl⟩
    exact ofNat_mem_of_lt k.isLt

end OpenTuring.OmegaInterpretation
