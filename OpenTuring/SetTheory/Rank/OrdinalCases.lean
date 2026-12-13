module
public import Foundation.FirstOrder.SetTheory.Ordinal

/-! The successor and successor-closed cases for an internal ordinal. -/
public section
namespace OpenTuring.SetTheory.Rank
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

@[expose] def SuccClosed (a : Ordinal V) : Prop := ∀ b < a, b.succ < a

theorem succ_or_closed (a : Ordinal V) :
    (∃ b : Ordinal V, a = b.succ) ∨ SuccClosed a := by
  classical
  by_cases closed : SuccClosed a
  · exact .inr closed
  · obtain ⟨b, failed⟩ := Classical.not_forall.mp closed
    have below : b < a := by
      by_contra no
      exact failed (fun yes => (no yes).elim)
    have stays : ¬b.succ < a := fun h => failed (fun _ => h)
    exact .inl ⟨b, le_antisymm (le_of_not_gt stays) (Ordinal.subset_succ_iff.mpr below)⟩

end OpenTuring.SetTheory.Rank
