module
public import OpenTuring.SetTheory.Classes.Coded.DescribedRecursion
public import OpenTuring.SetTheory.Classes.Coded.StageHistory

/-! The described-stage recursion computes the actual ambient relative
constructible stages while all its graphs remain in the class. -/
@[expose] public section

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => ConstructiblePoint X

theorem describedCoverNext_stages (data initial : Point)
    (start : (kpair.π₁ initial).val = relativeConstructibleStage X (∅ : V)) :
    StageUpdate (describedCoverNext data initial) where
  zero prior empty := by
    simpa only [describedCoverNext, empty, ite_true] using start
  successor prior nonzero next := by
    rw [describedCoverNext, ite_eq_right nonzero, ite_eq_left next]
    exact describedSuccessor_stage data (znth prior (⋃ˢ lh prior))
  limit prior nonzero limit := by
    rw [describedCoverNext, ite_eq_right nonzero, ite_eq_right limit, kpair.π₁_kpair]

theorem describedCoverAt_stage (data initial : Point)
    (start : (kpair.π₁ initial).val = relativeConstructibleStage X (∅ : V))
    (β : Ordinal V) :
    let level : Point := ⟨β, ordinal_in_class X β⟩
    (kpair.π₁ (describedCoverAt data initial level)).val =
      relativeConstructibleStage X (β : V) := by
  let level : Point := ⟨β, ordinal_in_class X β⟩
  let β' := ((TransitiveClass.ordinal_iff level).mpr β.ordinal).toOrdinal
  obtain ⟨f, attempt, length, reads⟩ :=
    transfiniteRec_attempt (describedCoverNext data initial)
      (describedCoverNext_defined data initial) β'.succ
  have hi : level ∈ lh f := length.symm ▸ mem_succ_self level
  have computes : znth f level = describedCoverAt data initial level :=
    reads level (mem_succ_self level)
  have inside : (β : V) ∈ lh f.val :=
    class_lh_val f ▸ (show (β : V) ∈ (lh f).val from hi)
  have stage := (describedCoverNext_stages data initial start).ambient_history
    attempt (β : V) inside
  change (kpair.π₁ (describedCoverAt data initial level)).val = _
  rw [← computes, class_pi1_val, class_nth_val attempt.1 hi]
  exact stage

end OpenTuring.SetTheory.RelativeHierarchy
