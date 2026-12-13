module
public import OpenTuring.Arithmetic.OmegaZF
import OpenTuring.Arithmetic.GuardedArithmetic
import OpenTuring.SetTheory.Arithmetic.OmegaAgreement

open OpenTuring.Arithmetic.Syntax
open OpenTuring.Logic.Membership

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder OpenTuring.Logic.FirstOrder.Expanded OpenTuring.OmegaInterpretation

example {V : Type} {E : V → V → Prop} (model : ZFModel E) (inh : Nonempty V)
    (φ : ArithmeticSentence) (env : Nat → V) :
    let domain := OmegaDomain.ofModel (GuardedArithmeticModel.ofZF model) inh
    OpenTuring.Logic.Membership.eval E (readArithmetic φ) env ↔ φ.Evalb (![] : Fin 0 → domain.Points) :=
  readArithmetic_eval (OmegaDomain.ofModel (GuardedArithmeticModel.ofZF model) inh) φ env

example {V : Type} {E G : V → V → Prop} (model : ZFModel E)
    (schemas : OpenTuring.SetTheory.Membership.Schemas E (Binary E G)) {inh : Nonempty V}
    (domain : OmegaDomain (⟨model, schemas⟩ : GuardedArithmeticModel E G (ZFModel E)) inh)
    {ξ : Type} (φ : Semiformula ℒₒᵣ ξ 1) (params : ξ → domain.Points) :
    ∃ subset : V, ∀ x, E x subset ↔ ∃ n : domain.Points, n.val = x ∧ φ.Eval ![n] params :=
  domain.separate_arithmetic φ params

example {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (model : ZFModel ((· ∈ ·) : V → V → Prop)) {inh : Nonempty V}
    (domain : OmegaDomain (GuardedArithmeticModel.ofZF model) inh)
    (formula : SigmaFormula) (env : Nat → arithmeticTranslation.Model V) :
    formula.value env ↔ formula.value (guardedPointsEquiv domain ∘ env) :=
  guarded_sigma_equiv domain formula env
