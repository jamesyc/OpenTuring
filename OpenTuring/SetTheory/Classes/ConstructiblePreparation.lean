module
public import OpenTuring.SetTheory.Classes.ConstructibleOrdinalClass
public import OpenTuring.SetTheory.Classes.ConstructibleOrder
public import OpenTuring.SetTheory.Classes.TransitiveClassOrder
public import OpenTuring.SetTheory.Classes.Preparation

/-! The actual constructible universe realizes the full host needed by
uniform preparation. Its closure and global order are constructed from the
ambient ZF model. Class selection is justified by transferred predecessor
ranking graphs, not by pure constructible Separation applied to new classes.
-/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Classes
variable {A : Type u} {V : Type} {M : Algebra A} (N : SquareContext M V)
variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem constructible_preparation_host (membership : ∀x y : V, N.mem x y ↔ x ∈ y)
    (closed : N.ClassComprehension) :
    ∃host before, (∀x, N.square.rel host x x ↔ RelativeConstructible (∅ : V) x) ∧
      N.OrdinalClosedClass host ∧ N.ClassWellOrder host before := by
  obtain ⟨host,reading,hostClosed⟩ := N.constructible_class membership closed (∅ : V)
  let : (ConstructiblePoint (∅ : V))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : V)
  obtain ⟨before,order⟩ := N.transitiveClass_classWellOrder membership closed reading
    (constructibleGlobalWellOrder (V := V))
  exact ⟨host,before,reading,hostClosed,order⟩

theorem constructible_preparation (membership : ∀x y : V, N.mem x y ↔ x ∈ y)
    (closed : N.ClassComprehension) {q : A} {w n palette : V}
    (omega : OpenTuring.SetTheory.Arithmetic.Omega N.mem w) (partition : N.PartitionProperty (N.succ n))
    (bounded : ∀u, OpenTuring.SetTheory.Membership.Ordinal N.mem u →
      ∃bound, ∀z, N.square.rel q u z → N.mem z bound) :
    ∃host delta, (∀x, N.square.rel host x x ↔ RelativeConstructible (∅ : V) x) ∧
      OpenTuring.SetTheory.Membership.Ordinal N.mem delta ∧ delta ≠ N.empty ∧
        ∀f table, RelativeConstructible (∅ : V) f → N.GraphFunction f →
          RelativeConstructible (∅ : V) table → N.GraphFunction table →
            N.GoodPreparation host q w n palette delta f table := by
  obtain ⟨host,before,reading,hostClosed,order⟩ := N.constructible_preparation_host membership closed
  obtain ⟨delta,ordinal,nonzero,works⟩ := N.preparation closed hostClosed order omega partition bounded
  exact ⟨host,delta,reading,ordinal,nonzero,fun f table fIn fFunction tableIn tableFunction =>
    works f table ((reading f).mpr fIn) fFunction ((reading table).mpr tableIn) tableFunction⟩

end OpenTuring.SquareRepresentation.SquareContext
