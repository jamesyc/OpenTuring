module
public import OpenTuring.SetTheory.Classes.EndEmbeddingTruth
public import OpenTuring.SetTheory.Classes.NumericFormulaWords

/-! Definable subsets agree on corresponding sets under a membership end embedding. -/
@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.MembershipEndEmbedding

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V W)
local notation "f" => j.toEmbedding

theorem map_record_tuples : f (formulaRecordTuples V) = formulaRecordTuples W := by
  simp only [formulaRecordTuples,j.map_tuple_universe,j.map_product,j.map_omega]

/-- Definable subsets of an old set are exactly the images of its
ground-model definable subsets. Normalizing the formula word places
its records in the image without a definition of the ground class. -/
theorem map_definableSubsets (S : V) : f (definableSubsets S) = definableSubsets (f S) := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro member
    obtain ⟨y,hy,rfl⟩ := (j.mem_image_iff z _).mp member
    obtain ⟨sub,w,wf,i,hi,t,tuple,arity,truth⟩ := (mem_definableSubsets y S).mp hy
    have seq := ((mem_tupleUniverse S t).mp tuple).1
    apply (mem_definableSubsets _ _).mpr
    refine ⟨j.map_subset sub, f w, (j.map_word_iff wf.1).mpr wf, f i,
      j.map_length w wf.1 ▸ (j.mem_iff i _).mpr hi, f t, j.map_tuple_universe S ▸ (j.mem_iff t _).mpr tuple, ?_, ?_⟩
    · rw [← j.map_arity wf.1,arity,j.map_succ,j.map_length t seq]
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff a S).mp ha
      rw [j.mem_iff,truth x hx,← j.map_cons t x seq]
      exact (j.map_satisfies wf).symm
  · intro member
    have sub := ((mem_definableSubsets _ _).mp member).1
    obtain ⟨u,inside,formed,k,hk,t,tuple,arity,truth⟩ := descriptors_of_record_tuples
      (subset_refl (formulaRecordTuples W)) member
    obtain ⟨w,wordIn,rfl⟩ := (j.mem_image_iff u (formulaRecordTuples V)).mp (j.map_record_tuples.symm ▸ inside)
    have sw := ((mem_tupleUniverse _ w).mp wordIn).1
    have wf := (j.map_word_iff sw).mp formed
    obtain ⟨i,hi,rfl⟩ := (j.mem_image_iff k (lh w)).mp ((j.map_length w sw).symm ▸ hk)
    obtain ⟨p,hp,rfl⟩ := (j.mem_image_iff t (tupleUniverse S)).mp ((j.map_tuple_universe S).symm ▸ tuple)
    have sp := ((mem_tupleUniverse S p).mp hp).1
    have len : nodeArity w i = succ (lh p) := j.toEmbedding.injective
      ((j.map_arity sw i).trans (arity.trans ((congrArg succ (j.map_length p sp).symm).trans (j.map_succ _).symm)))
    let selected (a : V) := Satisfies S w i (p ⁀' a)
    have defSel : ℒₛₑₜ-predicate[V] selected := by
      have := (satisfies_defines (V := V)).to_definable
      unfold selected
      definability
    let y := sep S selected defSel
    have choose (a : V) (ha : a ∈ S) : a ∈ y ↔ Satisfies S w i (p ⁀' a) :=
      mem_sep_iff.trans (and_iff_right ha)
    have agree (a : V) (ha : a ∈ S) : a ∈ y ↔ f a ∈ z := by
      rw [choose a ha,truth _ ((j.mem_iff a S).mpr ha),← j.map_cons p a sp]
      exact (j.map_satisfies wf).symm
    have isDef : y ∈ definableSubsets S := (mem_definableSubsets y S).mpr
      ⟨fun _ h => (mem_sep_iff.mp h).1,w,wf,i,hi,p,hp,len,choose⟩
    apply (j.mem_image_iff z _).mpr
    refine ⟨y,isDef,mem_ext_iff.mpr fun a => ?_⟩
    constructor
    · intro ha
      obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff a S).mp (sub a ha)
      exact (j.mem_iff x y).mpr ((agree x hx).mpr ha)
    · intro ha
      obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff a y).mp ha
      exact (agree x (mem_sep_iff.mp hx).1).mp hx

end OpenTuring.SetTheory.MembershipEndEmbedding
