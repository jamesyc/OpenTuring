module
public import OpenTuring.Theory.I0.Iteration.Hulls.FixedOrdinals

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs (functionGraphOver functionGraphOver_apply functionGraphOver_function value_of_entry)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Close an ordinal under a definable monotone ordinal operation.
The construction records a cofinal increasing sequence of the
prescribed length, computed in the ambient set model. -/
theorem ordinal_closure_clock (θ start : Ordinal V) (positive : ⊥ < θ) (limit : OpenTuring.SetTheory.Rank.SuccClosed θ)
    (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) (ordinals : ∀ a : Ordinal V, IsOrdinal (F a.val))
    (monotone : ∀ a b : Ordinal V, a ≤ b → F a.val ⊆ F b.val) :
    ∃ δ : Ordinal V, start < δ ∧ (∀ a ∈ δ.val, F a ∈ δ.val) ∧
      ∃ clock ∈ δ.val ^ θ.val,
        (∀ i ∈ θ.val, ∀ j ∈ θ.val, i ∈ j → value clock i ⊆ value clock j) ∧
        ∀ a ∈ δ.val, ∃ i ∈ θ.val, a ∈ value clock i := by
  let pool (h : V) := insert start.val (insert (F (⋃ˢ range h)) (range h))
  let step (h : V) := SetTheory.succ (⋃ˢ pool h)
  have stepDef : ℒₛₑₜ-function₁[V] step := by unfold step pool; definability
  let r := Replacement.transfiniteRec step stepDef
  have rDef : ℒₛₑₜ-function₁[V] r := Replacement.transfiniteRec_definable stepDef
  let history (a : V) := repl (fun i => (⟨i, r i⟩ₖ : V)) (by definability) a
  have reads (a : Ordinal V) : r a.val = step (history a.val) :=
    Replacement.transfiniteRec_spec step stepDef a
  have prior (a x : V) : x ∈ range (history a) ↔ ∃ i ∈ a, x = r i := by
    constructor
    · intro hx
      obtain ⟨i, entry⟩ := mem_range_iff.mp hx
      obtain ⟨j, hj, eq⟩ := (repl_spec _).mp entry
      exact ⟨j, hj, (kpair_inj eq).2⟩
    · rintro ⟨j, hj, rfl⟩
      exact mem_range_of_kpair_mem ((repl_spec _).mpr ⟨j, hj, rfl⟩)
  have poolOrdinal {h : V} (inside : ∀ x ∈ range h, IsOrdinal x) : ∀ x ∈ pool h, IsOrdinal x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | moved
    · exact start.ordinal
    · rcases mem_insert.mp moved with rfl | hx
      · exact ordinals (IsOrdinal.sUnion inside).toOrdinal
      · exact inside x hx
  have all : ∀ a : Ordinal V, IsOrdinal (r a.val) := by
    let P (a : V) := IsOrdinal (r a)
    apply transfinite_induction P (by unfold P; definability)
    intro a before
    have ordRange (x : V) (hx : x ∈ range (history a.val)) : IsOrdinal x := by
      obtain ⟨i, hi, rfl⟩ := (prior _ _).mp hx
      exact before (a.ordinal.of_mem hi).toOrdinal hi
    change IsOrdinal (r a.val)
    rw [reads a]
    exact (IsOrdinal.sUnion (poolOrdinal ordRange)).toOrdinal.succ.ordinal
  have priorOrd (a : Ordinal V) (x : V) (hx : x ∈ range (history a.val)) : IsOrdinal x := by
    obtain ⟨i, hi, rfl⟩ := (prior _ _).mp hx
    exact all (a.ordinal.of_mem hi).toOrdinal
  have below (a : Ordinal V) (x : V) (hx : x ∈ pool (history a.val)) : x ∈ r a.val := by
    rw [reads a]
    let b := (IsOrdinal.sUnion (poolOrdinal (priorOrd a))).toOrdinal
    let u := (poolOrdinal (priorOrd a) x hx).toOrdinal
    change u < b.succ
    exact lt_of_le_of_lt (show u ≤ b from subset_sUnion_of_mem hx) b.lt_succ
  have ascends (i j : Ordinal V) (ij : i < j) : r i.val ∈ r j.val :=
    below j _ (mem_insert.mpr (.inr (mem_insert.mpr (.inr ((prior _ _).mpr ⟨i.val, ij, rfl⟩)))))
  let time := history θ.val
  let δ := (IsOrdinal.sUnion (priorOrd θ)).toOrdinal
  have enters (i : Ordinal V) (hi : i < θ) : r i.val ∈ δ.val :=
    mem_sUnion_iff.mpr ⟨r i.succ.val, (prior _ _).mpr ⟨i.succ.val, limit i hi, rfl⟩, ascends i i.succ i.lt_succ⟩
  let clock := functionGraphOver θ.val r rDef
  have clockFn : clock ∈ δ.val ^ θ.val := functionGraphOver_function _ _ _ _ fun i hi =>
    enters (θ.ordinal.of_mem hi).toOrdinal hi
  letI := IsFunction.of_mem clockFn
  have clockReads (i : V) (hi : i ∈ θ.val) : value clock i = r i :=
    value_of_entry ((functionGraphOver_apply _ _ _ i (r i)).mpr ⟨hi, rfl⟩)
  have atStart : start < δ :=
    δ.ordinal.toIsTransitive.transitive _ (enters ⊥ positive) _ (below ⊥ _ (mem_insert.mpr (.inl rfl)))
  have unbounded (a : V) (ha : a ∈ δ.val) : ∃ i ∈ θ.val, a ∈ r i := by
    obtain ⟨v, ran, inV⟩ := mem_sUnion_iff.mp ha
    obtain ⟨i, hi, rfl⟩ := (prior _ _).mp ran
    exact ⟨i, hi, inV⟩
  refine ⟨δ, atStart, ?_, clock, clockFn, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, before⟩ := unbounded a ha
    let j := (θ.ordinal.of_mem hi).toOrdinal.succ
    let u := (δ.ordinal.of_mem ha).toOrdinal
    let b := (IsOrdinal.sUnion (priorOrd j)).toOrdinal
    have earlier : r i ∈ range (history j.val) := (prior _ _).mpr ⟨i, mem_succ_self i, rfl⟩
    have cap : u ≤ b := subset_trans ((all ((θ.ordinal.of_mem hi).toOrdinal)).toIsTransitive.transitive _ before)
      (subset_sUnion_of_mem earlier)
    have less : F b.val ∈ r j.val := below j _ (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))))
    have inRange : r j.val ∈ range time := (prior _ _).mpr ⟨j.val, limit _ hi, rfl⟩
    have compared : (ordinals u).toOrdinal ≤ (ordinals b).toOrdinal := monotone u b cap
    have belowClock : (ordinals b).toOrdinal < (all j).toOrdinal := less
    exact mem_sUnion_iff.mpr ⟨r j.val, inRange, lt_of_le_of_lt compared belowClock⟩
  · intro i hi j hj ij
    rw [clockReads i hi, clockReads j hj]
    exact (all (θ.ordinal.of_mem hj).toOrdinal).toIsTransitive.transitive _
      (ascends (θ.ordinal.of_mem hi).toOrdinal (θ.ordinal.of_mem hj).toOrdinal ij)
  · intro a ha
    obtain ⟨i, hi, before⟩ := unbounded a ha
    exact ⟨i, hi, (clockReads i hi).symm ▸ before⟩

end OpenTuring.Theory.I0.Iteration
