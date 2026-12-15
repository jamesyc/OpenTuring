module
public import OpenTuring.SetTheory.Supported.PathSlices
public import OpenTuring.SetTheory.Supported.Literals

/-! Raw atom and label actions through the singleton top path, and their
literal neighbourhood compatibility. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def atomDerivativeDef : SetTheorySemisentence 4 :=
  f“out pool level graph. ∃ atoms, (∀ a, a ∈ atoms ↔ a ∈ pool ∧ !Pool.isAtomDef a) ∧
    !pathSliceDef out atoms (!singleton.dfn level) graph”

def labelDerivativeDef : SetTheorySemisentence 4 :=
  f“out pool level graph. ∃ labels, (∀ b, b ∈ labels ↔ b ∈ pool ∧ !Pool.isLabelDef b) ∧
    !pathSliceDef out labels (!singleton.dfn level) graph”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem PathAt.singleton {level : V} (ordinal : IsOrdinal level) (proper : level ≠ 0) :
    PathAt ({level} : V) level := by
  refine ⟨?_,?_⟩
  · simpa using (Path.empty (V := V)).insert ordinal proper
  · simp [pathType]

noncomputable def atomDerivative (pool level graph : V) : V := pathSlice (Pool.atoms pool) {level} graph
noncomputable def labelDerivative (pool level graph : V) : V := pathSlice (Pool.labels pool) {level} graph

theorem atomDerivative_defines :
    ℒₛₑₜ-function₃[V] (atomDerivative : V → V → V → V) via atomDerivativeDef :=
  .mk fun v => by
    simp only [atomDerivativeDef,Semiformula.eval_ex]
    simp [Pool.isAtom_defines.iff,pathSlice_defines.iff,singleton.defined.iff,
      atomDerivative]
    constructor
    · rintro ⟨points,spec,eq⟩
      have same : points = Pool.atoms (v 1) :=
        mem_ext_iff.mpr (fun x => (spec x).trans (Pool.mem_atoms _ _).symm)
      exact same ▸ eq
    · intro eq
      exact ⟨Pool.atoms (v 1),fun x => Pool.mem_atoms _ x,eq⟩

theorem labelDerivative_defines :
    ℒₛₑₜ-function₃[V] (labelDerivative : V → V → V → V) via labelDerivativeDef :=
  .mk fun v => by
    simp only [labelDerivativeDef,Semiformula.eval_ex]
    simp [Pool.isLabel_defines.iff,pathSlice_defines.iff,singleton.defined.iff,
      labelDerivative]
    constructor
    · rintro ⟨points,spec,eq⟩
      have same : points = Pool.labels (v 1) :=
        mem_ext_iff.mpr (fun x => (spec x).trans (Pool.mem_labels _ _).symm)
      exact same ▸ eq
    · intro eq
      exact ⟨Pool.labels (v 1),fun x => Pool.mem_labels _ x,eq⟩

theorem atomDerivative_entry (pool level graph source target : V) :
    (⟨source,target⟩ₖ : V) ∈ atomDerivative pool level graph ↔
      source ∈ Pool.atoms pool ∧ target ∈ Pool.atoms pool ∧
        (⟨(⟨source,({level} : V)⟩ₖ : V),(⟨target,({level} : V)⟩ₖ : V)⟩ₖ : V) ∈ graph :=
  pathSlice_entry ..

theorem labelDerivative_entry (pool level graph source target : V) :
    (⟨source,target⟩ₖ : V) ∈ labelDerivative pool level graph ↔
      source ∈ Pool.labels pool ∧ target ∈ Pool.labels pool ∧
        (⟨(⟨source,({level} : V)⟩ₖ : V),(⟨target,({level} : V)⟩ₖ : V)⟩ₖ : V) ∈ graph :=
  pathSlice_entry ..

theorem Automorphism.atomDerivative {order : DefinableGlobalWellOrder V}
    {pool books level graph : V} (auto : Automorphism pool books level graph)
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level) (proper : level ≠ 0) :
    Permutation (Pool.atoms pool) (Supported.atomDerivative pool level graph) := by
  apply auto.pathSlice_permutation
  · intro point member
    obtain ⟨pointIn,atom⟩ := (Pool.mem_atoms ..).mp member
    exact TokenAt.code closed index pointIn (PathAt.singleton ordinal proper) (Or.inl atom) (fun _ => atom)
  · intro source target entry
    rw [Pool.mem_atoms,Pool.mem_atoms]
    exact ⟨fun h => ⟨(auto.target_type entry).vertex_in,(auto.atoms entry).mp h.2⟩,
      fun h => ⟨(auto.source_type entry).vertex_in,(auto.atoms entry).mpr h.2⟩⟩

theorem Automorphism.labelDerivative {order : DefinableGlobalWellOrder V}
    {pool books level graph : V} (auto : Automorphism pool books level graph)
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level) (proper : level ≠ 0) :
    Permutation (Pool.labels pool) (Supported.labelDerivative pool level graph) := by
  apply auto.pathSlice_permutation
  · intro point member
    obtain ⟨pointIn,label⟩ := (Pool.mem_labels ..).mp member
    exact TokenAt.code closed index pointIn (PathAt.singleton ordinal proper) (Or.inr label)
      (fun zero => (proper zero).elim)
  · intro source target entry
    rw [Pool.mem_labels,Pool.mem_labels]
    exact ⟨fun h => ⟨(auto.target_type entry).vertex_in,(auto.labels entry).mp h.2⟩,
      fun h => ⟨(auto.source_type entry).vertex_in,(auto.labels entry).mpr h.2⟩⟩

theorem Automorphism.raw_incidence {pool books level graph atom label atomImage labelImage : V}
    (auto : Automorphism pool books level graph)
    (atomEdge : (⟨atom,atomImage⟩ₖ : V) ∈ Supported.atomDerivative pool level graph)
    (labelEdge : (⟨label,labelImage⟩ₖ : V) ∈ Supported.labelDerivative pool level graph) :
    Pool.Incidence atom label ↔ Pool.Incidence atomImage labelImage := by
  obtain ⟨atomIn,atomImageIn,one⟩ := (atomDerivative_entry ..).mp atomEdge
  obtain ⟨labelIn,labelImageIn,two⟩ := (labelDerivative_entry ..).mp labelEdge
  simpa only [TokenIncidence,tokenPath_pair,tokenVertex_pair,
    (Pool.mem_atoms ..).mp atomIn |>.2,(Pool.mem_atoms ..).mp atomImageIn |>.2,
    (Pool.mem_labels ..).mp labelIn |>.2,(Pool.mem_labels ..).mp labelImageIn |>.2,
    true_and] using auto.incidence _ _ _ _ one two

theorem Automorphism.neighbourhood_image {order : DefinableGlobalWellOrder V}
    {pool books level graph label labelImage : V} (auto : Automorphism pool books level graph)
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level) (proper : level ≠ 0)
    (labelEdge : (⟨label,labelImage⟩ₖ : V) ∈ Supported.labelDerivative pool level graph) :
    image (Supported.atomDerivative pool level graph) (neighbourhood pool label) =
      neighbourhood pool labelImage := by
  have permutation := auto.atomDerivative closed index ordinal proper
  apply mem_ext_iff.mpr
  intro target
  constructor
  · intro member
    obtain ⟨source,sourceIn,edge⟩ := mem_relationImage.mp member
    obtain ⟨_,incidence⟩ := (mem_neighbourhood ..).mp sourceIn
    exact (mem_neighbourhood ..).mpr
      ⟨((atomDerivative_entry ..).mp edge).2.1,(auto.raw_incidence edge labelEdge).mp incidence⟩
  · intro member
    obtain ⟨targetIn,incidence⟩ := (mem_neighbourhood ..).mp member
    obtain ⟨source,edge⟩ := mem_range_iff.mp (permutation.onto.symm ▸ targetIn)
    have sourceIn := ((atomDerivative_entry ..).mp edge).1
    exact mem_relationImage.mpr ⟨source,(mem_neighbourhood ..).mpr
      ⟨sourceIn,(auto.raw_incidence edge labelEdge).mpr incidence⟩,edge⟩

end OpenTuring.SetTheory.Supported
