module
public import OpenTuring.Theory.NFU.ConstructibleClasses
public import OpenTuring.Theory.NFU.Partition
public import OpenTuring.SetTheory.Classes.ConstructiblePreparation

/-! Uniform preparation in the actual fixed class universe of NFU with
Infinity and full CS. The host is its constructed inner universe L, while
the admitted table relation is an arbitrary represented ambient class.
-/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
variable {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity E)

theorem fixed_constructible_preparation {q : model.FixedRelation} {n palette : model.FixedPoint}
    (partition : (model.fixedSquareContext cs).PartitionProperty ((model.fixedSquareContext cs).succ n))
    (bounded : ∀u, OpenTuring.SetTheory.Membership.Ordinal (model.fixedSquareContext cs).mem u →
      ∃bound, ∀z, (model.fixedSquareContext cs).square.rel q u z → (model.fixedSquareContext cs).mem z bound) :
    letI := model.fixed_foundationZF cs infinity
    ∃host delta, (∀x, (model.fixedSquareContext cs).square.rel host x x ↔
      RelativeConstructible (∅ : model.FixedPoint) x) ∧
        OpenTuring.SetTheory.Membership.Ordinal (model.fixedSquareContext cs).mem delta ∧
          delta ≠ (model.fixedSquareContext cs).empty ∧
            ∀f table, RelativeConstructible (∅ : model.FixedPoint) f →
              (model.fixedSquareContext cs).GraphFunction f →
                RelativeConstructible (∅ : model.FixedPoint) table →
                  (model.fixedSquareContext cs).GraphFunction table →
                    (model.fixedSquareContext cs).GoodPreparation host q (ω : model.FixedPoint)
                      n palette delta f table := by
  let := model.fixed_foundationZF cs infinity
  exact (model.fixedSquareContext cs).constructible_preparation (fun _ _ => Iff.rfl)
    (model.fixed_classComprehension cs)
    ((OpenTuring.SetTheory.Arithmetic.omega_iff (ω : model.FixedPoint)).mpr rfl) partition bounded

end OpenTuring.Theory.NFU.SetModel
