module
public import OpenTuring.SetTheory.Classes.ClassWellOrder
public import OpenTuring.SetTheory.Classes.TransitiveClassDefinitions
public import OpenTuring.SetTheory.Classes.TransitiveClassCollapse
public import OpenTuring.SetTheory.Square.FoundationDefinitions
public import OpenTuring.SetTheory.Square.FoundationOperations
public import OpenTuring.SetTheory.Order.OrdinalCardinal

/-! Lift a definable global order of a transitive inner model to the
surrounding class universe. The inner model supplies actual ordinal
collapse graphs for predecessor sets. Their absoluteness gives the stronger
ambient minimum property, even for subsets with arbitrary class parameters.
-/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.Order
variable {A : Type u} {V : Type} {M : Algebra A} (N : SquareContext M V)
variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem transitiveClass_classWellOrder (membership : ∀x y : V, N.mem x y ↔ x ∈ y)
    (closed : N.ClassComprehension) {host : A} (hostReading : ∀x, N.square.rel host x x ↔ P x)
    (order : DefinableGlobalWellOrder (Subtype P)) : ∃before, N.ClassWellOrder host before := by
  obtain ⟨ambient,defined,_,ambientReading⟩ := TransitiveClass.ambient_relation order.defined
  obtain ⟨before,beforeReading⟩ := closed ambient (N.foundation_relation membership defined)
  have comparison (x y : Subtype P) : N.square.rel before x.val y.val ↔ order.relation x y :=
    (beforeReading x.val y.val).trans (ambientReading x y)
  refine ⟨before,?_,?_,?_,?_⟩
  · intro x inHost loop
    let point : Subtype P := ⟨x,(hostReading x).mp inHost⟩
    exact order.irrefl point ((comparison point point).mp loop)
  · intro x y z xHost yHost zHost first second
    let a : Subtype P := ⟨x,(hostReading x).mp xHost⟩
    let b : Subtype P := ⟨y,(hostReading y).mp yHost⟩
    let c : Subtype P := ⟨z,(hostReading z).mp zHost⟩
    exact (comparison a c).mpr (order.trans ((comparison a b).mp first) ((comparison b c).mp second))
  · intro x y xHost yHost
    let a : Subtype P := ⟨x,(hostReading x).mp xHost⟩
    let b : Subtype P := ⟨y,(hostReading y).mp yHost⟩
    rcases order.compare a b with first | same | second
    · exact Or.inl ((comparison a b).mpr first)
    · exact Or.inr (Or.inl (congrArg Subtype.val same))
    · exact Or.inr (Or.inr ((comparison b a).mpr second))
  · intro x inHost
    let point : Subtype P := ⟨x,(hostReading x).mp inHost⟩
    obtain ⟨height,graph,collapse⟩ := order.segment_collapse point
    have ambientCollapse := TransitiveClass.collapse_val ambientReading collapse
    refine ⟨(order.segment point).val,height.val.val,?_,graph.val,?_,?_,?_,?_⟩
    · intro y
      constructor
      · intro member
        have inside := (membership y (order.segment point).val).mp member
        let element : Subtype P := ⟨y,TransitiveClass.mem (order.segment point).property inside⟩
        exact ⟨(hostReading y).mpr element.property,(comparison element point).mpr
          ((order.segment_spec element point).mp inside)⟩
      · rintro ⟨known,prior⟩
        let element : Subtype P := ⟨y,(hostReading y).mp known⟩
        exact (membership y (order.segment point).val).mpr
          ((order.segment_spec element point).mpr ((comparison element point).mp prior))
    · exact N.internal_ordinal_of_foundation membership
        ((TransitiveClass.ordinal_iff height.val).mp height.ordinal)
    · exact (N.foundation_functionOn_iff membership graph.val (order.segment point).val).mpr
        ⟨IsFunction.of_mem ambientCollapse.function,domain_eq_of_mem_function ambientCollapse.function⟩
    · intro y
      apply (membership y height.val.val).trans
      rw [←ambientCollapse.onto,mem_range_iff]
      exact exists_congr fun z => (N.foundation_at_iff membership graph.val z y).symm
    · intro a b y z first second
      exact (beforeReading a b).trans
        (((ambientCollapse.reflects a b y z ((N.foundation_at_iff membership graph.val a y).mp first)
          ((N.foundation_at_iff membership graph.val b z).mp second)).2).trans (membership y z).symm)

end OpenTuring.SquareRepresentation.SquareContext
