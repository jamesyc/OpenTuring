module
public import OpenTuring.Theory.ZF.ORear.SevenHead.Syntax
public import OpenTuring.Arithmetic.NativePA.Pairing
public import OpenTuring.Calculus.SevenHead.Internal.Codes

/-! The compact source uses the second summand in Cantor pairing, whereas the
arithmetic library uses the first. This dictionary proves the swap on the
whole arithmetic model, using the defining quadratic equation. -/
@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.SevenHead.FFLCompactCodes
export OpenTuring.Arithmetic.NativePA.Pairing
  (wrap wrap_raw wrap_inj wrap_le wrap_lt raw_zero raw_add raw_mul raw_one raw_nat
    raw_two raw_three raw_four raw_cantor)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

theorem wrap_imp (a b : V) : wrap (OpenTuring.Internal.imp a b) =
    CompactSyntax.imp (wrap a) (wrap b) := by
  apply PAM.ext
  simp only [OpenTuring.Internal.imp, CompactSyntax.imp, wrap_raw, raw_mul, raw_four, raw_cantor]

theorem wrap_mem (a b : V) : wrap (OpenTuring.Internal.mem a b) =
    CompactSyntax.mem (wrap a) (wrap b) := by
  apply PAM.ext
  simp only [OpenTuring.Internal.mem, CompactSyntax.mem, wrap_raw, raw_mul, raw_four, raw_cantor, raw_add, raw_one]

theorem wrap_all (a p : V) : wrap (OpenTuring.Internal.all a p) =
    CompactSyntax.all (wrap a) (wrap p) := by
  apply PAM.ext
  simp only [OpenTuring.Internal.all, CompactSyntax.all, wrap_raw, raw_mul, raw_four, raw_cantor, raw_add, raw_two]

theorem wrap_eqc (a b : V) : wrap (OpenTuring.Internal.eqc a b) =
    CompactSyntax.eqc (wrap a) (wrap b) := by
  apply PAM.ext
  simp only [OpenTuring.Internal.eqc, CompactSyntax.eqc, wrap_raw, raw_mul, raw_four, raw_cantor, raw_add, raw_three]

end OpenTuring.Theory.ZF.ORear.SevenHead.FFLCompactCodes
