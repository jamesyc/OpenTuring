module
public import OpenTuring.SetTheory.Supported.TypedRelationsSlices

/-! Restriction of a proper finite slice along consecutive sort indices. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ProperSlice.restrict {top : Ordinal V} {length smaller : Nat}
    {levels : Fin (length+2) → V} (slice : ProperSlice top levels)
    (indices : Fin (smaller+2) → Fin (length+2))
    (adjacent : ∀ i : Fin (smaller+1), NextSort (indices i.castSucc) (indices i.succ)) :
    ProperSlice top (fun i => levels (indices i)) :=
  ⟨fun i => slice.bounded (indices i),fun i => slice.proper (indices i),fun i => slice.below (adjacent i)⟩

theorem ProperSlice.shift {top : Ordinal V} {length smaller : Nat}
    {levels : Fin (length+2) → V} (slice : ProperSlice top levels) (start : Nat)
    (available : start+smaller+2 ≤ length+2) :
    ProperSlice top (fun i : Fin (smaller+2) => levels ⟨start+i.val,by omega⟩) := by
  apply slice.restrict
  intro i
  unfold NextSort
  simp only [Fin.val_castSucc,Fin.val_succ]
  omega

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
