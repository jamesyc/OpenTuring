module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankPowers

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary PreservesSatisfaction ReadsTuple at_iff_mem_kpair)
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Coding.FormulaWords (Prepends prepends_exists cases_mem_succ_nat)
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (x y : V) => x ∈ y)

private theorem after_prepend {g a b args images longer after : V}
    (reads : ReadsTuple g args images) (natural : lh args ∈ (ω : V)) (image : At E g a b)
    (add : Prepends a args longer) (mapped : Prepends b images after) : ReadsTuple g longer after := by
  refine ⟨mapped.sequence,by rw [add.length,mapped.length,reads.length],fun i hi => ?_⟩
  rw [add.length] at hi
  rcases (cases_mem_succ_nat natural).2 i hi with rfl | ⟨k,hk,rfl⟩
  · rw [add.head,mapped.head]
    exact image
  · rw [add.tail k hk,mapped.tail k (reads.length.symm ▸ hk)]
    exact reads.each k hk

/-- Relativize coded satisfaction to a transitive set and its image,
which may be a different transitive set. Both are members of the
ambient domain of the elementary map. -/
theorem preserves_on_moving_rank {D S T f h : V} (large : CodedElementary D f)
    (source : IsTransitive S) (target : IsTransitive T) (ss : S ⊆ D) (ts : T ⊆ D)
    (sIn : S ∈ D) (tIn : T ∈ D) (image : At E f S T)
    (fn : h ∈ T ^ S) (sub : h ⊆ f) : PreservesSatisfaction S T h := by
  intro word wf index hi args tuple images reads
  obtain ⟨translated,compiled⟩ := relativizedWord_exists word
  have natural := (wf.2.2 index hi).1
  have n := tuple.2.1.symm ▸ natural
  have targetTuple : Tuple T images (nodeArity word index) := by
    refine ⟨reads.sequence,reads.length.trans tuple.2.1,fun y hy => ?_⟩
    obtain ⟨k,hit⟩ := mem_range_iff.mp hy
    have pos : k ∈ lh args := reads.length ▸ reads.sequence.lt_lh_of_mem hit
    exact (reads.sequence.znth_eq_of_mem hit) ▸ (mem_of_mem_functions fn ((at_iff_mem_kpair _ _ _).mp (reads.each k pos))).2
  obtain ⟨longer,added⟩ := prepends_exists S args n
  obtain ⟨after,mapped⟩ := prepends_exists T images (reads.length.symm ▸ n)
  have args' := added.tuple ⟨tuple.1,tuple.2.1,subset_trans tuple.2.2 ss⟩ natural sIn
  rw [← compiled.arity hi] at args'
  have bridge : ReadsTuple f args images :=
    ⟨reads.sequence,reads.length,fun k hk => (at_iff_mem_kpair _ _ _).mpr (sub _ ((at_iff_mem_kpair _ _ _).mp (reads.each k hk)))⟩
  have truth := large.2 translated (compiled.wellFormed wf) index (compiled.length.symm ▸ hi)
    longer args' after (after_prepend bridge n image added mapped)
  exact (relativized_satisfaction source ss sIn wf compiled hi tuple added).trans
    (truth.trans (relativized_satisfaction target ts tIn wf compiled hi targetTuple mapped).symm)

/-- The ordinary restriction of an elementary rank map to an internal
transitive set is a coded elementary map into the image set. -/
theorem restriction_to_image {D S T f : V} (large : CodedElementary D f) (ff : f ∈ D ^ D) (dt : IsTransitive D)
    (source : IsTransitive S) (target : IsTransitive T) (sIn : S ∈ D) (tIn : T ∈ D)
    (image : At E f S T) : f ↾ S ∈ T ^ S ∧ PreservesSatisfaction S T (f ↾ S) := by
  have sub := dt.transitive S sIn
  have rangeIn := dt.transitive T tIn
  obtain ⟨j,reads,elem⟩ := large.decoded_elementary
  let s : OpenTuring.SetTheory.Coding.AssignmentCode.Domain E D := ⟨S,sIn⟩
  have mapped := (reads.at_iff s _).mp image
  have inside {x y : V} (hx : x ∈ S) (edge : (⟨x,y⟩ₖ : V) ∈ f) : y ∈ T := by
    let a : OpenTuring.SetTheory.Coding.AssignmentCode.Domain E D := ⟨x,sub _ hx⟩
    have atY := (reads.at_iff a _).mp ((at_iff_mem_kpair _ _ _).mpr edge)
    have h := (elem.mem_iff a s).mp hx
    change (j a).val ∈ (j s).val at h
    rw [atY,mapped] at h
    exact h
  have fn : f ↾ S ∈ T ^ S := by
    apply mem_function.intro
    · intro p hp
      obtain ⟨edge,x,hx,y,rfl⟩ := mem_restrict_iff.mp hp
      exact mem_prod_iff.mpr ⟨x,hx,y,inside hx edge,rfl⟩
    · intro x hx
      obtain ⟨y,hit,unique⟩ := exists_unique_of_mem_function ff x (sub _ hx)
      exact ⟨y,kpair_mem_restrict_iff.mpr ⟨hit,hx⟩,fun z hz => unique z (kpair_mem_restrict_iff.mp hz).1⟩
  exact ⟨fn,preserves_on_moving_rank large source target sub rangeIn sIn tIn image fn (restrict_subset f S)⟩

end OpenTuring.Theory.I0.Iteration
