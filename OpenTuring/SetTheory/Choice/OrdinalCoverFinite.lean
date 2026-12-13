module
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover

public section

open OpenTuring.SetTheory.Choice (CoverCode)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem OrdinalCover.image {C A : V} (cover : OrdinalCover C A)
    (f : V → V) (defined : ℒₛₑₜ-function₁[V] f) : OrdinalCover C (repl f defined A) := by
  let B := repl f defined A
  let graph := functionGraphOver A f defined
  have bounded (x : V) (hx : x ∈ A) : f x ∈ B := (repl_spec _).mpr ⟨x, hx, rfl⟩
  have function : graph ∈ B ^ A := functionGraphOver_function A B f defined bounded
  refine cover.comp function (mem_ext_iff.mpr fun y => ?_)
  rw [mem_range_iff, show y ∈ B ↔ ∃ x ∈ A, y = f x from repl_spec _]
  exact exists_congr fun x => functionGraphOver_apply A f defined x y

theorem OrdinalCover.singleton {C : V} (inhabited : IsNonempty C) (a : V) : OrdinalCover C ({a} : V) := by
  have defined : ℒₛₑₜ-function₁[V] (fun _ => a) := by definability
  have image := (OrdinalCover.carrier C).image (fun _ => a) defined
  have same : repl (fun _ => a) defined C = ({a} : V) := by
    obtain ⟨c, inside⟩ := inhabited.nonempty
    exact mem_ext_iff.mpr fun x =>
      (repl_spec _).trans ⟨fun ⟨_, _, eq⟩ => mem_singleton_iff.mpr eq,
        fun h => ⟨c, inside, mem_singleton_iff.mp h⟩⟩
  exact same ▸ image

/-- Use the fixed two-element index set to combine two covers. -/
theorem OrdinalCover.union {C A B : V} (left : OrdinalCover C A) (right : OrdinalCover C B) :
    OrdinalCover C (A ∪ B) := by
  obtain ⟨p, hp⟩ := left.exists_code
  obtain ⟨q, hq⟩ := right.exists_code
  let a : V := ⟨A, p⟩ₖ
  let b : V := ⟨B, q⟩ₖ
  let f : V := !⟦a, b⟧
  let two := (IsOrdinal.nat (ofNat_mem_ω 2 : (2 : V) ∈ (ω : V))).toOrdinal
  have seq : Seq f := doubleton_seq a b
  letI : IsFunction f := seq.IsFunction
  have first : (⟨(0 : V), a⟩ₖ : V) ∈ f :=
    Seq.subset_seqCons !⟦a⟧ b _ ((mem_singleton_seq_iff a a).mpr rfl)
  have length : lh !⟦a⟧ = (1 : V) := by
    change lh ((∅ : V) ⁀' a) = SetTheory.succ (∅ : V)
    rw [seq_empty.lh_seqCons, lh_empty]
  have second : (⟨(1 : V), b⟩ₖ : V) ∈ f := length ▸ Seq.mem_seqCons !⟦a⟧ b
  have readA := value_of_entry first
  have readB := value_of_entry second
  have atIndex (i : V) (hi : i ∈ (two : V)) : CoverCode C (indexedSet f i) (kpair.π₂ (value f i)) := by
    rcases (mem_two_iff i).mp hi with rfl | rfl
    · simpa only [indexedSet, readA, a, kpair.π₁_kpair, kpair.π₂_kpair] using hp
    · simpa only [indexedSet, readB, b, kpair.π₁_kpair, kpair.π₂_kpair] using hq
  have covered := OrdinalCover.indexedUnion (C := C) (F := f) two fun i hi => atIndex i hi
  have same : OpenTuring.SetTheory.Graphs.indexedUnion (two : V) f = A ∪ B := by
    apply mem_ext_iff.mpr
    intro x
    rw [mem_indexedUnion, mem_union_iff]
    constructor
    · rintro ⟨i, hi, hx⟩
      rcases (mem_two_iff i).mp hi with rfl | rfl
      · exact .inl (by simpa only [indexedSet, readA, a, kpair.π₁_kpair] using hx)
      · exact .inr (by simpa only [indexedSet, readB, b, kpair.π₁_kpair] using hx)
    · rintro (hx | hx)
      · exact ⟨0, (mem_two_iff 0).mpr (.inl rfl), by simpa only [indexedSet, readA, a, kpair.π₁_kpair] using hx⟩
      · exact ⟨1, (mem_two_iff 1).mpr (.inr rfl), by simpa only [indexedSet, readB, b, kpair.π₁_kpair] using hx⟩
  exact same ▸ covered

theorem OrdinalCover.insert_point {C A : V} (cover : OrdinalCover C A)
    (inhabited : IsNonempty C) (x : V) : OrdinalCover C (insert x A) := by
  have shape : ({x} : V) ∪ A = insert x A := mem_ext_iff.mpr fun _ => by simp [mem_insert]
  exact shape ▸ (OrdinalCover.singleton inhabited x).union cover

end OpenTuring.SetTheory.Choice
