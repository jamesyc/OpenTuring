module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.SetTheory.Coding.CodedRestrictions
public import OpenTuring.SetTheory.Coding.FiniteFormulaEncoding

public section

open OpenTuring.OmegaInterpretation
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At Domain)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary restrictedGraph restrictedGraph_at at_iff_mem_kpair)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (a b : V) => a ∈ b)

/-- Dropping irrelevant records from a coded elementary map leaves its
ordinary set-theoretic function graph. -/
theorem restricted_function {D code : V} (coded : CodedElementary D code) :
    restrictedGraph code D ∈ D ^ D := by
  obtain ⟨f, reads, _⟩ := coded.decoded_elementary
  apply mem_function.intro
  · intro p hp
    unfold restrictedGraph at hp
    exact (mem_sep_iff.mp hp).1
  · intro x hx
    let a : Domain E D := ⟨x, hx⟩
    have edge : At E code x (f a).val := (reads.at_iff a _).mpr rfl
    refine ⟨(f a).val, (at_iff_mem_kpair _ _ _).mp ((restrictedGraph_at _ _ _ _).mpr
      ⟨hx, (f a).property, edge⟩), fun y pair => ?_⟩
    have original := ((restrictedGraph_at _ _ _ _).mp ((at_iff_mem_kpair _ _ _).mpr pair)).2.2
    exact ((reads.at_iff a y).mp original).symm

theorem restrict_graph_idempotent (D code : V) :
    restrictedGraph (restrictedGraph code D) D = restrictedGraph code D := by
  have bounded (g : V) : restrictedGraph g D ⊆ D ×ˢ D := by
    intro p hp
    unfold restrictedGraph at hp
    exact (mem_sep_iff.mp hp).1
  apply mem_ext_iff.mpr
  intro p
  by_cases inside : p ∈ D ×ˢ D
  · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp inside
    exact (at_iff_mem_kpair _ _ _).symm.trans ((restrictedGraph_at _ _ _ _).trans
      ((and_iff_right hx).trans ((and_iff_right hy).trans (at_iff_mem_kpair _ _ _))))
  · exact iff_of_false (fun h => inside (bounded _ p h)) (fun h => inside (bounded _ p h))

end OpenTuring.Theory.I0.Iteration
