module
public import OpenTuring.Arithmetic.OmegaZF
import OpenTuring.SetTheory.Arithmetic.OmegaAgreement

open OpenTuring.Arithmetic.Syntax
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.Logic.FirstOrder OpenTuring.OmegaInterpretation

example {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {G : V → V → Prop} {base : Prop}
    [Expanded.GuardedArithmeticBase (fun x y : V => x ∈ y) base]
    {laws : Expanded.GuardedArithmeticModel (fun x y : V => x ∈ y) G base}
    {inh : Nonempty V} (D : Expanded.OmegaDomain laws inh) (p : SigmaFormula)
    (env : Nat → arithmeticTranslation.Model V) :
    p.value env ↔ p.value (guardedPointsEquiv D ∘ env) :=
  guarded_sigma_equiv D p env
