module
public import OpenTuring.SetTheory.Classes.OrdinalSamples
public import OpenTuring.SetTheory.Order.OrdinalSampleEnumeration
public import OpenTuring.SetTheory.Membership.FoundationGraphs

/-! Convert the actual order-type witnesses used by class preparation
to canonical increasing represented sequences in the same set model. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Membership OpenTuring.SetTheory.Arithmetic

variable {A : Type u} {V : Type} {M : Algebra A} (N : SquareContext M V)
variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem ordinal_native (membership : ∀ x y : V, N.mem x y ↔ x ∈ y)
    {object : V} (ordinal : OpenTuring.SetTheory.Membership.Ordinal N.mem object) : IsOrdinal object where
  transitive x inside y below := (membership y object).mp
    (ordinal.transitive x ((membership x object).mpr inside) y ((membership y x).mpr below))
  trichotomy x xIn y yIn := by
    rcases ordinal.ordered.compare x y ((membership x object).mpr xIn) ((membership y object).mpr yIn)
      with before | same | after
    · exact .inl ((membership x y).mp before)
    · exact .inr (.inl same)
    · exact .inr (.inr ((membership y x).mp after))

theorem ordinal_internal (membership : ∀ x y : V, N.mem x y ↔ x ∈ y)
    {object : V} (ordinal : IsOrdinal object) : OpenTuring.SetTheory.Membership.Ordinal N.mem object := by
  let _ := ordinal
  have transitive {point : V} (typed : IsOrdinal point) :
      OpenTuring.SetTheory.Membership.Transitive N.mem point := by
    intro x inside y below
    exact (membership y point).mpr
      (typed.transitive x ((membership x point).mp inside) y ((membership y x).mp below))
  refine ⟨transitive ordinal,?_,?_,?_,?_,?_⟩
  · intro x inside
    exact transitive (IsOrdinal.of_mem ((membership x object).mp inside))
  · intro x _ loop
    exact mem_irrefl x ((membership x x).mp loop)
  · intro x y z _ _ zIn before after
    exact transitive (IsOrdinal.of_mem ((membership z object).mp zIn)) y after x before
  · intro x y xIn yIn
    rcases ordinal.trichotomy x ((membership x object).mp xIn) y ((membership y object).mp yIn)
      with before | same | after
    · exact .inl ((membership x y).mpr before)
    · exact .inr (.inl same)
    · exact .inr (.inr ((membership y x).mpr after))
  · intro subset included populated
    obtain ⟨x,member⟩ := populated
    let _ : IsNonempty subset := ⟨x,(membership x subset).mp member⟩
    obtain ⟨least,inside,minimal⟩ := SetTheory.foundation subset
    have leastIn := (membership least subset).mpr inside
    refine ⟨least,leastIn,?_⟩
    intro y yIn
    rcases ordinal.trichotomy least ((membership least object).mp (included least leastIn))
      y ((membership y object).mp (included y yIn)) with before | same | after
    · exact .inr ((membership least y).mpr before)
    · exact .inl same
    · exact (minimal y ((membership y subset).mp yIn) after).elim

theorem OrderTypeWitness.increasing_inverse
    (membership : ∀ x y : V, N.mem x y ↔ x ∈ y)
    {sample length graph : V} (witness : N.OrderTypeWitness N.mem sample length graph)
    (ordinals : ∀ x ∈ sample, IsOrdinal x) :
    OpenTuring.SetTheory.Order.OrdinalSample.Enumerates length sample (reverseGraph graph) := by
  have same : N.mem = (fun x y : V => x ∈ y) := funext fun x => funext fun y => propext (membership x y)
  have atRead (x y : V) : At N.mem graph x y ↔ (⟨x,y⟩ₖ : V) ∈ graph := by
    rw [same]
    exact OpenTuring.SetTheory.Arithmetic.at_iff graph x y
  have function : IsFunction graph ∧ SetTheory.domain graph = sample := by
    have onDomain := witness.functionOn
    rw [same] at onDomain
    exact (OpenTuring.SetTheory.Arithmetic.functionOn_iff graph sample).mp onDomain
  have onto : SetTheory.range graph = length := by
    apply mem_ext_iff.mpr
    intro y
    rw [mem_range_iff]
    exact (exists_congr fun x => (atRead x y).symm).trans
      ((witness.onto y).symm.trans (membership y length))
  have represented : graph ∈ length ^ sample := by
    simpa only [onto,function.2] using isFunction_iff.mp function.1
  exact OpenTuring.SetTheory.Order.OrdinalSample.Enumerates.of_inverse_order
    (ordinal_native N membership witness.ordinal) represented onto ordinals
    (fun x y i j first second =>
      (membership x y).symm.trans ((witness.order x y i j ((atRead x i).mpr first)
        ((atRead y j).mpr second)).trans (membership i j)))

theorem OrderType.increasing_enumeration
    (membership : ∀ x y : V, N.mem x y ↔ x ∈ y) (order : DefinableGlobalWellOrder V)
    {sample length : V} (witness : N.OrderType N.mem sample length)
    (ordinals : ∀ x ∈ sample, IsOrdinal x) :
    OpenTuring.SetTheory.Order.OrdinalSample.Enumerates length sample
      (OpenTuring.SetTheory.Order.OrdinalSample.enumerate order length sample) := by
  obtain ⟨graph,properties⟩ := witness
  exact OpenTuring.SetTheory.Order.OrdinalSample.enumerate_spec order
    ⟨reverseGraph graph,properties.increasing_inverse N membership ordinals⟩

theorem OrdinalSample.increasing_enumeration
    (membership : ∀ x y : V, N.mem x y ↔ x ∈ y) (order : DefinableGlobalWellOrder V)
    {ordinalClass : A} {sample length : V} (witness : N.OrdinalSample ordinalClass length sample) :
    OpenTuring.SetTheory.Order.OrdinalSample.Enumerates length sample
      (OpenTuring.SetTheory.Order.OrdinalSample.enumerate order length sample) :=
  witness.2.increasing_enumeration N membership order
    (fun x inside => ordinal_native N membership (witness.1 x ((membership x sample).mpr inside)).1)

theorem orderType_of_increasing_enumeration
    (membership : ∀ x y : V, N.mem x y ↔ x ∈ y)
    {sample length sequence : V}
    (enumeration : OpenTuring.SetTheory.Order.OrdinalSample.Enumerates length sample sequence) :
    N.OrderType N.mem sample length := by
  have same : N.mem = (fun x y : V => x ∈ y) := funext fun x => funext fun y => propext (membership x y)
  have lengthOrdinal : IsOrdinal length := enumeration.length_eq ▸ isOrdinal_lh sequence
  have domain : SetTheory.domain sequence = length :=
    enumeration.seq.lh_eq_domain_of.symm.trans enumeration.length_eq
  have represented : reverseGraph sequence ∈ length ^ sample := by
    simpa only [domain,enumeration.range_eq] using reverseGraph_function enumeration.injective
  have atRead (x y : V) : At N.mem (reverseGraph sequence) x y ↔ (⟨y,x⟩ₖ : V) ∈ sequence := by
    rw [same,OpenTuring.SetTheory.Arithmetic.at_iff,reverseGraph_entry]
  refine ⟨reverseGraph sequence,ordinal_internal N membership lengthOrdinal,?_,?_,?_⟩
  · rw [same,OpenTuring.SetTheory.Arithmetic.functionOn_iff]
    exact ⟨IsFunction.of_mem represented,domain_eq_of_mem_function represented⟩
  · intro point
    rw [membership]
    constructor
    · intro inside
      exact ⟨znth sequence point,(atRead _ _).mpr (enumeration.entry inside)⟩
    · rintro ⟨x,edge⟩
      exact enumeration.length_eq ▸ enumeration.seq.lt_lh_of_mem ((atRead _ _).mp edge)
  · intro x y i j first second
    have one := (atRead _ _).mp first
    have two := (atRead _ _).mp second
    have relation := enumeration.increasing i (enumeration.length_eq ▸ enumeration.seq.lt_lh_of_mem one)
      j (enumeration.length_eq ▸ enumeration.seq.lt_lh_of_mem two)
    rw [enumeration.seq.znth_eq_of_mem one,enumeration.seq.znth_eq_of_mem two] at relation
    exact (membership x y).trans (relation.symm.trans (membership i j).symm)

end OpenTuring.SquareRepresentation.SquareContext
