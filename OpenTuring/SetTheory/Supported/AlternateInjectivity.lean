module
public import OpenTuring.SetTheory.Supported.AlternateWitnesses

/-! A nonempty alternate extension determines its source type and all
its source members, by label injectivity and total surjective decoding. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem alternate_type_unique {order : DefinableGlobalWellOrder V}
    {pool books firstGraph secondGraph beta gamma delta X Y object : V}
    (closed : ClosedPool order pool)
    (one : object ∈ alternate pool books firstGraph beta delta X)
    (two : object ∈ alternate pool books secondGraph gamma delta Y) : beta = gamma := by
  obtain ⟨first, firstChosen, firstLiteral⟩ := mem_alternate.mp one
  obtain ⟨second, secondChosen, secondLiteral⟩ := mem_alternate.mp two
  have equal := literal_injective closed firstChosen.1 secondChosen.1 (firstLiteral.symm.trans secondLiteral)
  have reservoirs := firstChosen.2.1.symm.trans ((congrArg Pool.reservoir equal).trans secondChosen.2.1)
  exact (kpair_inj reservoirs).1

theorem alternate_subset_reflects {order : DefinableGlobalWellOrder V}
    {pool books graph beta delta carrier X Y : V}
    (closed : ClosedPool order pool) (betaIn : beta ∈ pool) (deltaIn : delta ∈ pool)
    (codes : beta ≠ 0 → value books beta ⊆ pool) (decoder : Decoding pool books beta carrier graph)
    (typed : X ⊆ carrier)
    (included : alternate pool books graph beta delta X ⊆ alternate pool books graph beta delta Y) : X ⊆ Y := by
  intro object objectIn
  obtain ⟨label, chosen, entry, _⟩ := decoding_label_exists closed betaIn deltaIn codes decoder typed objectIn closed.empty
  have imageIn := included (literal pool label) (mem_alternate.mpr ⟨label, chosen, rfl⟩)
  obtain ⟨other, otherChosen, sameLiteral⟩ := mem_alternate.mp imageIn
  have equal := literal_injective closed chosen.1 otherChosen.1 sameLiteral
  obtain ⟨target, targetIn, otherEntry⟩ := otherChosen.2.2.2
  have same : object = target := decoder.unique entry (equal.symm ▸ otherEntry)
  exact same.symm ▸ targetIn

theorem alternate_injective {order : DefinableGlobalWellOrder V}
    {pool books graph beta delta carrier X Y : V}
    (closed : ClosedPool order pool) (betaIn : beta ∈ pool) (deltaIn : delta ∈ pool)
    (codes : beta ≠ 0 → value books beta ⊆ pool) (decoder : Decoding pool books beta carrier graph)
    (firstTyped : X ⊆ carrier) (secondTyped : Y ⊆ carrier)
    (same : alternate pool books graph beta delta X = alternate pool books graph beta delta Y) : X = Y :=
  SetTheory.subset_antisymm
    (alternate_subset_reflects closed betaIn deltaIn codes decoder firstTyped (fun _ member => same ▸ member))
    (alternate_subset_reflects closed betaIn deltaIn codes decoder secondTyped (fun _ member => same.symm ▸ member))

theorem alternate_ne_singleton {order : DefinableGlobalWellOrder V}
    {pool books graph beta delta carrier X object : V}
    (closed : ClosedPool order pool) (betaIn : beta ∈ pool) (deltaIn : delta ∈ pool)
    (codes : beta ≠ 0 → value books beta ⊆ pool) (decoder : Decoding pool books beta carrier graph)
    (typed : X ⊆ carrier) : alternate pool books graph beta delta X ≠ ({object} : V) := by
  intro same
  rcases eq_empty_or_isNonempty X with empty | populated
  · rw [empty, alternate_empty] at same
    exact not_mem_empty (same.symm ▸ mem_singleton_iff.mpr rfl)
  · obtain ⟨first, firstIn, second, secondIn, different⟩ := alternate_two_members closed betaIn deltaIn codes decoder typed populated
    exact different ((mem_singleton_iff.mp (same ▸ firstIn)).trans (mem_singleton_iff.mp (same ▸ secondIn)).symm)

end OpenTuring.SetTheory.Supported
