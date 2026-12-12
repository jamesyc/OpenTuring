module
public import Turing.Theory.ZF.ORear.SevenHead.Syntax
public import Turing.Arithmetic.NativePA.Pairing
public import Turing.Calculus.SevenHead.Internal.Codes

/-! The compact source uses the second summand in Cantor pairing, whereas the
arithmetic library uses the first. This dictionary proves the swap on the
whole arithmetic model, using the defining quadratic equation. -/
@[expose] public section
namespace Turing.Theory.ZF.ORear.SevenHead.FFLCompactCodes
export Turing.Arithmetic.NativePA.Pairing
  (wrap wrap_raw wrap_inj wrap_le wrap_lt raw_zero raw_add raw_mul raw_one raw_nat
    raw_two raw_three raw_four raw_cantor)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Turing.ClassicalProof.Arithmetic Turing.ClassicalProof.Arithmetic.PAM
attribute [local instance] Turing.Arithmetic.NativePA.arithmeticStructure
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := Turing.Arithmetic.NativePA.model

theorem wrap_imp (a b : V) : wrap (Turing.Internal.imp a b) =
    CompactSyntax.imp (wrap a) (wrap b) := by
  apply PAM.ext
  simp only [Turing.Internal.imp, CompactSyntax.imp, wrap_raw, raw_mul, raw_four, raw_cantor]

theorem wrap_mem (a b : V) : wrap (Turing.Internal.mem a b) =
    CompactSyntax.mem (wrap a) (wrap b) := by
  apply PAM.ext
  simp only [Turing.Internal.mem, CompactSyntax.mem, wrap_raw, raw_mul, raw_four, raw_cantor, raw_add, raw_one]

theorem wrap_all (a p : V) : wrap (Turing.Internal.all a p) =
    CompactSyntax.all (wrap a) (wrap p) := by
  apply PAM.ext
  simp only [Turing.Internal.all, CompactSyntax.all, wrap_raw, raw_mul, raw_four, raw_cantor, raw_add, raw_two]

theorem wrap_eqc (a b : V) : wrap (Turing.Internal.eqc a b) =
    CompactSyntax.eqc (wrap a) (wrap b) := by
  apply PAM.ext
  simp only [Turing.Internal.eqc, CompactSyntax.eqc, wrap_raw, raw_mul, raw_four, raw_cantor, raw_add, raw_three]

end Turing.Theory.ZF.ORear.SevenHead.FFLCompactCodes
