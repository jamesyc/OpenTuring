module
public import OpenTuring.Theory.NFU.GraphFiniteRepresentations
public import OpenTuring.Theory.NFU.GeneratedInduction
public import OpenTuring.Theory.NFU.FixedPoints

/-! An inductive set in the fixed domain from adjunction Infinity.
Internally generated graph naturals form a stable collection. Its glued
root is fixed, without asserting pointwise fixedness of the collection. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

structure GraphNaturalCollection (zero source : V) : Prop where
  zeroGraph : model.GraphZero zero
  generated : Generated E model.GraphSuccessor (model.singleton zero) source
  total : ∀ x, E x source → ∃ y, model.GraphSuccessor x y

theorem graphNaturals_exists (infinity : AdjunctionInfinity E) :
    ∃ zero source, model.GraphNaturalCollection zero source := by
  obtain ⟨family, closed⟩ := infinity.family
  obtain ⟨zero, zeroGraph, zeroRepresented⟩ := model.graph_zero_represented closed
  obtain ⟨source, _, generated⟩ := model.generated_exists
    (model.graphSuccessor_defined 0 1 rfl) (model.singleton zero)
  have represented : ∀ x, E x source → model.HasGraphInFamily family x := by
    apply model.generated_induction generated (model.hasGraphInFamily_defined family (fun _ => 0) 0)
    · intro x hx
      exact ((model.mem_singleton x zero).mp hx).symm ▸ zeroRepresented
    · intro x y _ previous step
      exact model.hasGraphInFamily_successor closed previous step
  refine ⟨zero, source, zeroGraph, generated, ?_⟩
  intro x hx
  obtain ⟨y, step, _⟩ := model.graph_successor_represented closed (represented x hx)
  exact ⟨y, step⟩

namespace GraphNaturalCollection
variable {model} {zero source : V} (naturals : model.GraphNaturalCollection zero source)
include naturals

theorem zero_mem : E zero source :=
  naturals.generated.includes zero ((model.mem_singleton zero zero).mpr rfl)

theorem successor_mem {x y : V} (member : E x source) (step : model.GraphSuccessor x y) :
    E y source := naturals.generated.closed x y member step

theorem induction {P : V → Prop} {t : Int}
    (defined : Definable E (fun _ : Fin 1 => t) (fun args => P (args 0)))
    (base : P zero)
    (step : ∀ x y, E x source → P x → model.GraphSuccessor x y → P y) :
    ∀ x, E x source → P x := by
  apply model.generated_induction naturals.generated defined
  · intro x hx
    exact ((model.mem_singleton x zero).mp hx).symm ▸ base
  · exact step

theorem contained : ∀ x, E x source → model.IsGraphType x :=
  naturals.induction (model.isGraphType_defined (fun _ => 0) 0) naturals.zeroGraph.1
    (fun _ _ _ _ step => step.2.1)

theorem raise_mem : ∀ x, E x source → E (model.graphRaise x) source := by
  let types : Fin 2 → Int := Fin.cases 6 (fun _ => 0)
  have function : Definable E types (fun args => model.graphRaise (args 1) = args 0) :=
    model.graphRaise_defined 1 0 rfl
  have inside : Definable E types (fun args => E (args 0) source) := Definable.mem_parameter 0 source
  have defined := function.substitute (f := fun args => model.graphRaise (args 0))
    (P := fun y _ => E y source) inside
  apply naturals.induction (P := fun x => E (model.graphRaise x) source) (t := 0) defined
  · exact (model.graphZero_fixed naturals.zeroGraph).symm ▸ naturals.zero_mem
  · intro x y _ previous step
    exact naturals.successor_mem previous (model.graphRaise_successor step)

theorem stable : model.GraphStable source := by
  obtain ⟨image, _, imageSpec⟩ := model.graphRaise_image_exists source
  have inside : ∀ x, E x source → E x image := by
    apply naturals.induction (P := fun x => E x image) (t := 0)
      (Definable.mem_parameter (types := fun _ : Fin 1 => 0) 0 image)
    · exact (imageSpec zero).mpr ⟨zero, naturals.zero_mem, model.graphZero_fixed naturals.zeroGraph⟩
    · intro x y _ inImage step
      obtain ⟨old, member, same⟩ := (imageSpec x).mp inImage
      obtain ⟨next, successor⟩ := naturals.total old member
      have raised : model.GraphSuccessor x (model.graphRaise next) :=
        same ▸ model.graphRaise_successor successor
      exact (imageSpec y).mpr ⟨next, naturals.successor_mem member successor,
        model.graphSuccessor_unique raised step⟩
  intro y
  constructor
  · intro member
    exact (imageSpec y).mp (inside y member)
  · rintro ⟨x, member, same⟩
    exact same ▸ naturals.raise_mem x member

theorem transitive : model.GraphTransitive source := by
  have edge : Definable E (fun _ : Fin 2 => 0)
      (fun args => model.GraphMembership (args 0) (args 1)) :=
    model.graphMembership_defined 0 1 rfl
  have member : Definable E (fun _ : Fin 2 => 0) (fun args => E (args 0) source) :=
    Definable.mem_parameter 0 source
  have defined : Definable E (fun _ : Fin 1 => 0)
      (fun args => ∀ y, model.GraphMembership y (args 0) → E y source) :=
    (edge.imp member).all_first
  change ∀ x, E x source → ∀ y, model.GraphMembership y x → E y source
  apply naturals.induction (P := fun x => ∀ y, model.GraphMembership y x → E y source) (t := 0) defined
  · intro y edge
    exact (naturals.zeroGraph.2 y edge).elim
  · intro x y hx previous step z member
    rcases (step.2.2 z).mp member with old | same
    · exact previous z old
    · exact same.symm ▸ hx

end GraphNaturalCollection

/-- The raw graph-type form of an inductive set, using the internally
represented zero and successor operations. -/
def GraphInductive (omega : V) : Prop :=
  ∃ zero, model.GraphZero zero ∧ model.GraphMembership zero omega ∧
    ∀ x, model.GraphMembership x omega →
      ∃ y, model.GraphMembership y omega ∧ model.GraphSuccessor x y

/-- The raw inductive graph type needs only setwise stability. -/
theorem fixedInfinity_of_adjunctionInfinity
    (infinity : AdjunctionInfinity E) :
    ∃ omega, model.GraphFixed omega ∧ model.GraphInductive omega := by
  obtain ⟨zero, source, naturals⟩ := model.graphNaturals_exists infinity
  obtain ⟨omega, fixedOmega, members⟩ := model.graph_glue_stable naturals.contained naturals.stable
  refine ⟨omega, fixedOmega, zero, naturals.zeroGraph, (members zero).mpr naturals.zero_mem, ?_⟩
  intro x hx
  have member := (members x).mp hx
  obtain ⟨y, step⟩ := naturals.total x member
  exact ⟨y, (members y).mpr (naturals.successor_mem member step), step⟩

/-- On fixed elements, successor is fixed by equivariance and uniqueness.
No assumption about members of arbitrary fixed graph types is used. -/
theorem fixed_inductive_of_adjunctionInfinity (infinity : AdjunctionInfinity E) :
    ∃start : model.FixedPoint, Inductive model.FixedMembership start := by
  obtain ⟨start,fixedStart,zero,zeroSpec,zeroMember,next⟩ := model.fixedInfinity_of_adjunctionInfinity infinity
  have fixedZero : model.GraphFixed zero := ⟨zeroSpec.1,model.graphZero_fixed zeroSpec⟩
  refine ⟨⟨start,fixedStart⟩,⟨⟨zero,fixedZero⟩,fun x => zeroSpec.2 x.val,zeroMember⟩,?_⟩
  intro x member
  obtain ⟨y,yMember,step⟩ := next x.val member
  have raised := model.graphRaise_successor step
  rw [x.property.2] at raised
  have fixedY : model.GraphFixed y := ⟨step.2.1,model.graphSuccessor_unique raised step⟩
  refine ⟨⟨y,fixedY⟩,?_,yMember⟩
  intro z
  exact (step.2.2 z.val).trans (or_congr Iff.rfl
    ⟨fun same => Subtype.ext same,congrArg Subtype.val⟩)

end OpenTuring.Theory.NFU.SetModel
