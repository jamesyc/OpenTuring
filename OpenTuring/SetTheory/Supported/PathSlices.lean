module
public import OpenTuring.SetTheory.Supported.AutomorphismOperations

/-! Restricting a path automorphism to a fixed path and a preserved vertex
sort. The resulting action is again an actual represented permutation. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def pathSliceDef : SetTheorySemisentence 4 :=
  f“out points path graph. ∀ edge, edge ∈ out ↔ edge ∈ !prod.dfn points points ∧
    ∃ source target, edge = !kpair.dfn source target ∧
      !atDef graph (!kpair.dfn source path) (!kpair.dfn target path)”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def pathSlice (points path graph : V) : V :=
  boundedRelationGraph points points
    (fun source target => (⟨(⟨source,path⟩ₖ : V),(⟨target,path⟩ₖ : V)⟩ₖ : V) ∈ graph)
    (by definability)

theorem pathSlice_entry (points path graph source target : V) :
    (⟨source,target⟩ₖ : V) ∈ pathSlice points path graph ↔
      source ∈ points ∧ target ∈ points ∧
        (⟨(⟨source,path⟩ₖ : V),(⟨target,path⟩ₖ : V)⟩ₖ : V) ∈ graph :=
  boundedRelationGraph_reads

theorem pathSlice_defines :
    ℒₛₑₜ-function₃[V] (pathSlice : V → V → V → V) via pathSliceDef :=
  .mk fun v => by
    change pathSliceDef.Evalb v ↔ v 0 = pathSlice (v 1) (v 2) (v 3)
    rw [mem_ext_iff]
    simp [pathSliceDef,prod.defined.iff,kpair.defined.iff,at_defines.iff,pathSlice,mem_boundedRelationGraph]

theorem pathSlice_reverse (points path graph : V) :
    pathSlice points path (reverseGraph graph) = reverseGraph (pathSlice points path graph) := by
  apply mem_ext_iff.mpr
  intro edge
  constructor
  · intro member
    obtain ⟨_,source,target,rfl,_⟩ := mem_boundedRelationGraph.mp member
    obtain ⟨sourceIn,targetIn,raised⟩ := (pathSlice_entry ..).mp member
    exact reverseGraph_entry.mpr ((pathSlice_entry ..).mpr
      ⟨targetIn,sourceIn,reverseGraph_entry.mp raised⟩)
  · intro member
    obtain ⟨target,source,rfl,entry⟩ := (mem_reverseGraph _ _).mp member
    obtain ⟨targetIn,sourceIn,raised⟩ := (pathSlice_entry ..).mp entry
    exact (pathSlice_entry ..).mpr ⟨sourceIn,targetIn,reverseGraph_entry.mpr raised⟩

theorem Automorphism.pathSlice_function {pool books level graph points path : V}
    (auto : Automorphism pool books level graph)
    (typed : ∀ point ∈ points, TokenAt pool level (⟨point,path⟩ₖ : V))
    (stable : ∀ source target, (⟨source,target⟩ₖ : V) ∈ graph →
      (tokenVertex source ∈ points ↔ tokenVertex target ∈ points)) :
    pathSlice points path graph ∈ points ^ points := by
  let _ := auto.function
  apply boundedRelationGraph_function
  intro source sourceIn
  obtain ⟨target,_,entry⟩ := exists_of_mem_function auto.function_on (⟨source,path⟩ₖ : V)
    ((mem_tokens ..).mpr (typed source sourceIn))
  have targetTyped := auto.target_type entry
  have pathEq : tokenPath target = path := by
    simpa only [tokenPath_pair] using (auto.paths entry).symm
  have shape : target = (⟨tokenVertex target,path⟩ₖ : V) := targetTyped.1.trans (congrArg (kpair _) pathEq)
  have targetIn : tokenVertex target ∈ points := (stable _ _ entry).mp (by simpa using sourceIn)
  refine ⟨tokenVertex target,⟨targetIn,shape ▸ entry⟩,?_⟩
  intro other otherData
  exact (kpair_inj (IsFunction.unique otherData.2 (shape ▸ entry))).1

theorem Automorphism.pathSlice_injective {pool books level graph points path : V}
    (auto : Automorphism pool books level graph) : Injective (pathSlice points path graph) := by
  intro first second target one two
  exact (kpair_inj (auto.injective _ _ _ ((pathSlice_entry ..).mp one).2.2
    ((pathSlice_entry ..).mp two).2.2)).1

theorem Automorphism.pathSlice_permutation {pool books level graph points path : V}
    (auto : Automorphism pool books level graph)
    (typed : ∀ point ∈ points, TokenAt pool level (⟨point,path⟩ₖ : V))
    (stable : ∀ source target, (⟨source,target⟩ₖ : V) ∈ graph →
      (tokenVertex source ∈ points ↔ tokenVertex target ∈ points)) :
    Permutation points (pathSlice points path graph) := by
  refine ⟨auto.pathSlice_function typed stable,auto.pathSlice_injective,?_⟩
  have reverseFunction := auto.reverse.pathSlice_function typed
    (fun source target entry => (stable target source (reverseGraph_entry.mp entry)).symm)
  have domainEq := domain_eq_of_mem_function reverseFunction
  rwa [pathSlice_reverse,domain_reverseGraph] at domainEq

theorem pathSlice_compose {pool books level first second points path : V}
    (one : Automorphism pool books level first) (two : Automorphism pool books level second)
    (typed : ∀ point ∈ points, TokenAt pool level (⟨point,path⟩ₖ : V))
    (stableOne : ∀ source target, (⟨source,target⟩ₖ : V) ∈ first →
      (tokenVertex source ∈ points ↔ tokenVertex target ∈ points))
    (stableTwo : ∀ source target, (⟨source,target⟩ₖ : V) ∈ second →
      (tokenVertex source ∈ points ↔ tokenVertex target ∈ points)) :
    pathSlice points path (SetTheory.compose first second) =
      SetTheory.compose (pathSlice points path first) (pathSlice points path second) := by
  let _ := one.function
  have stable : ∀ source target, (⟨source,target⟩ₖ : V) ∈ SetTheory.compose first second →
      (tokenVertex source ∈ points ↔ tokenVertex target ∈ points) := by
    intro source target entry
    obtain ⟨middle,before,after⟩ := kpair_mem_compose_iff.mp entry
    exact (stableOne source middle before).trans (stableTwo middle target after)
  have firstPerm := one.pathSlice_permutation typed stableOne
  have secondPerm := two.pathSlice_permutation typed stableTwo
  apply function_ext ((one.compose two).pathSlice_function typed stable)
    (firstPerm.compose secondPerm).function
  intro source sourceIn target targetIn entry
  obtain ⟨_,_,parent⟩ := (pathSlice_entry ..).mp entry
  obtain ⟨middle,before,after⟩ := kpair_mem_compose_iff.mp parent
  obtain ⟨lower,lowerIn,firstEdge⟩ := exists_of_mem_function firstPerm.function source sourceIn
  have middleEq : (⟨lower,path⟩ₖ : V) = middle :=
    IsFunction.unique ((pathSlice_entry ..).mp firstEdge).2.2 before
  exact kpair_mem_compose_iff.mpr ⟨lower,firstEdge,(pathSlice_entry ..).mpr
    ⟨lowerIn,targetIn,middleEq.symm ▸ after⟩⟩

theorem pathSlice_identity {points path carrier : V}
    (typed : ∀ point ∈ points, (⟨point,path⟩ₖ : V) ∈ carrier) :
    pathSlice points path (SetTheory.identity carrier) = SetTheory.identity points := by
  apply mem_ext_iff.mpr
  intro edge
  constructor
  · intro member
    obtain ⟨_,source,target,rfl,_⟩ := mem_boundedRelationGraph.mp member
    obtain ⟨sourceIn,_,parent⟩ := (pathSlice_entry ..).mp member
    exact kpair_mem_identity_iff.mpr ⟨sourceIn,(kpair_inj (kpair_mem_identity_iff.mp parent).2).1⟩
  · intro member
    let _ := IsFunction.of_mem (identity_mem_function points)
    obtain ⟨source,target,rfl⟩ := IsFunction.mem_eq_kpair member
    obtain ⟨sourceIn,rfl⟩ := kpair_mem_identity_iff.mp member
    exact (pathSlice_entry ..).mpr ⟨sourceIn,sourceIn,kpair_mem_identity_iff.mpr ⟨typed source sourceIn,rfl⟩⟩

end OpenTuring.SetTheory.Supported
