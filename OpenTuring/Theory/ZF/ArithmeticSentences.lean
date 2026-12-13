module
public import OpenTuring.Arithmetic.OmegaZF
public import OpenTuring.Arithmetic.OmegaReading
public import OpenTuring.Arithmetic.OmegaSigma
public import OpenTuring.Arithmetic.SigmaTranslation

open OpenTuring.Logic.Membership
@[expose] public section
open OpenTuring.Arithmetic.Syntax

namespace OpenTuring.Theory.ZF
open OpenTuring.Logic.FirstOrder
open OpenTuring.Logic.FirstOrder.Expanded
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- A membership sentence reads an arithmetic sentence in the internal
naturals of every ZF model. No standardness or Choice is imposed. -/
structure ReadsOnOmega (H : Formula) (φ : ArithmeticSentence) : Prop where
  closed : Closed H
  reads : ∀ (V : Type) (E : V → V → Prop) (inhabited : Nonempty V) (model : Model E)
    (s : Nat → V) (D : OmegaDomain (GuardedArithmeticModel.ofZF model) inhabited),
    eval E H s ↔ φ.Evalb (![] : Fin 0 → D.Points)

/-- The explicit Σ₁ representation is valid in every ZF model, including
models with nonstandard natural numbers. -/
theorem ReadsOnOmega.sigma_representation {H : Formula} {φ : ArithmeticSentence}
    (reading : ReadsOnOmega H φ) (sigma : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    ∃ p : SigmaFormula, p.bound 0 ∧
      (∀ (V : Type) (E : V → V → Prop) (inhabited : Nonempty V) (model : Model E)
        (s env : Nat → V), (∀ i, OpenTuring.SetTheory.Arithmetic.NatObject E (env i)) →
          (eval E H s ↔ p.internalEval E env)) ∧
      ∀ env : Nat → Nat, p.value env ↔ φ.Evalb (![] : Fin 0 → Nat) := by
  obtain ⟨p,scope,rep⟩ := sigma_representable φ sigma
  refine ⟨p,scope,?_,?_⟩
  · intro V E inhabited model s env nat
    obtain ⟨w,omega⟩ := ZFModel.omega model s
    let L := GuardedArithmeticModel.ofZF model
    let D : OmegaDomain L inhabited := ⟨w,omega⟩
    let family : Nat → D.Points := fun i =>
      ⟨env i, ((L.squareContext inhabited).natObject_iff omega _).mp (nat i)⟩
    have same : (fun i : Fin 0 => family i.val) = ![] := funext fun i => i.elim0
    exact (reading.reads V E inhabited model s D).trans
      (((same ▸ rep D.Points family)).trans (D.sigma_eval p family).symm)
  · intro env
    have same : (fun i : Fin 0 => env i.val) = ![] := funext fun i => i.elim0
    exact same ▸ (rep Nat env).symm

end OpenTuring.Theory.ZF
