module
public import OpenTuring.SetTheory.Arithmetic.SigmaReading
public import OpenTuring.Arithmetic.OmegaSigma

open OpenTuring.Logic.Membership
@[expose] public section
open OpenTuring.Arithmetic.Syntax

namespace OpenTuring.OmegaInterpretation

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.Logic.FirstOrder
variable {V : Type} [SetStructure V] [inh : Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {G : V → V → Prop} {base : Prop}
    [Expanded.GuardedArithmeticBase (fun x y : V => x ∈ y) base]
    {laws : Expanded.GuardedArithmeticModel (fun x y : V => x ∈ y) G base}

/-- Both readings evaluate the same relational arithmetic formula on
the same underlying sets, including nonstandard model naturals. -/
theorem guarded_sigma_iff (D : Expanded.OmegaDomain laws inh) (p : SigmaFormula)
    (foundation : Nat → arithmeticTranslation.Model V) (guarded : Nat → D.Points)
    (same : ∀ i, (foundation i).val = (guarded i).val) :
    p.value foundation ↔ p.value guarded := by
  have eq := funext same
  exact (sigma_internal_eval p foundation).symm.trans (eq ▸ (D.sigma_eval p guarded))

/-- Both carriers consist of exactly the model's ω. The equivalence keeps the underlying set. -/
def guardedPointsEquiv (D : Expanded.OmegaDomain laws inh) : arithmeticTranslation.Model V ≃ D.Points where
  toFun x := ⟨x.val, by
    change x.val ∈ D.omega
    rw [(OpenTuring.SetTheory.Arithmetic.omega_iff D.omega).mp D.specification]
    exact model_mem_omega x⟩
  invFun x := pointOfNatObject ⟨D.omega, D.specification, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem guarded_sigma_equiv (D : Expanded.OmegaDomain laws inh) (p : SigmaFormula)
    (env : Nat → arithmeticTranslation.Model V) :
    p.value env ↔ p.value (guardedPointsEquiv D ∘ env) :=
  guarded_sigma_iff D p env _ (fun _ => rfl)

end OpenTuring.OmegaInterpretation
