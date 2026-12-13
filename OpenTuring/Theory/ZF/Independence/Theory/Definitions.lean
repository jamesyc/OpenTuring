module
public import OpenTuring.Theory.ZF.Independence.Theory.Craig
public import OpenTuring.FirstOrder.MembershipLanguage
public import OpenTuring.Arithmetic.Interpretation.AxStep
public import OpenTuring.Arithmetic.Interpretation.CodeFunction
public import OpenTuring.Arithmetic.Interpretation.Marker

@[expose] public section
/-! # The theories `T` and `U`

* `T ι` (arithmetic): axioms `σ ⋏ ⊤ⁿ` where `n` is a C-trace of `chiS 0 (kax σ)`, i.e. of the
  translation of `∀e (Mark e → Ĵσ)`.
* `U ι` (set language): axioms `θ ⋏ ⊤ⁿ` where `n` is a C-trace of `chiS 0 θ` (everything C
  proves, Craig-padded).

Both are Δ1 by `craigTheory_delta1`. -/
namespace OpenTuring.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Interpretation

variable (ι : Interp ℒₛₑₜ)

/-- The arithmetic theory: Craig-padded sentences whose marker translation C proves. -/
noncomputable def theoryT : ArithmeticTheory := craigTheory ℒₒᵣ (OpenTuring.Arithmetic.Interpretation.codeFunction ι)

noncomputable instance theoryT_delta1 : (theoryT ι).Δ₁ := craigTheory_delta1 ℒₒᵣ (OpenTuring.Arithmetic.Interpretation.codeFunction ι)

/-- The set-language theory: Craig-padded C-theorems. -/
noncomputable def theoryU : Theory ℒₛₑₜ := craigTheory ℒₛₑₜ OpenTuring.Arithmetic.CodeFunction.identity

noncomputable instance theoryU_delta1 : theoryU.Δ₁ := craigTheory_delta1 ℒₛₑₜ OpenTuring.Arithmetic.CodeFunction.identity

end OpenTuring.Halting
