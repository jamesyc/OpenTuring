module
import OpenTuring.Theory.NFU.Preparation

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.PA

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
open OpenTuring.Theory.NFU
variable {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity E)

example {q : model.FixedRelation} {n palette : model.FixedPoint}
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
                      n palette delta f table :=
  model.fixed_constructible_preparation cs infinity partition bounded
