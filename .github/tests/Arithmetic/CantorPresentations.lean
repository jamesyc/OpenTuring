module
import OpenTuring.Encoding.Pairing.CantorInverseLaws
import OpenTuring.Encoding.Pairing.ModelDecode

set_option warningAsError true
assert_not_imported OpenTuring.ClassicalProof.Arithmetic.Models
  OpenTuring.Theory.NF.Axioms OpenTuring.Theory.ZF.Axioms

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Encoding.Pairing OpenTuring.Internal

-- Foundation's exact graph and the scheduler pairing use the same orientation.
example : modelCantor (0 : Nat) 2 = 5 ∧ modelCantor (2 : Nat) 0 = 3 := by
  rw [← cantor_eq_modelCantor, ← cantor_eq_modelCantor, cantor_nat, cantor_nat]
  decide

-- Membership in the graph and decoding agree at all model values, not just numerals.
example {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b : V) :
    cantorDecode (modelCantor a b) = (a, b) :=
  (cantor_decode_iff _ _ _).mpr (cantor_eq_modelCantor _ _)
