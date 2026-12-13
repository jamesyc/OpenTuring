module
public import OpenTuring.Calculus.SevenHead.Internal.Tait.Equations
public import OpenTuring.Calculus.SevenHead.Generic.Logic
public import OpenTuring.Arithmetic.ProofInduction
@[expose] public section
/-! # The calculus inside a model, and induction on formulas in models of PA

`IntLogic V` is a portable calculus (`OpenTuring.Calculus.SevenHead.Generic.EqLogic`) on the codes of
`V` whose provability predicate is first-order definable. Translation uses
full PA induction with arbitrary model parameters, so its target calculus
need not come with a particular arithmetic complexity certificate. -/
namespace OpenTuring.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.SevenHead.Generic

/-- The syntax and semantics of a first-order presentation of provability. -/
class ProvabilityPresentation (V : Type*) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (Presentation : Type*) where
  eval : Presentation → V → Prop
  definable (D : Presentation) : ℒₒᵣ-predicate (eval D)

instance {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    ProvabilityPresentation V (𝚺ᴬ₁.Semisentence 1) where
  eval D x := D.val.Evalb ![x]
  definable D := ⟨Rewriting.emb D.val, fun v => by
    simp only [Semiformula.eval_emb, ←Matrix.fun_eq_vec_one]⟩

instance {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    ProvabilityPresentation V (FFL.FirstOrder.Semiformula ℒₒᵣ V 1) where
  eval D x := D.Eval ![x] id
  definable D := ⟨D, fun v => by simp only [←Matrix.fun_eq_vec_one]⟩

/-- A calculus on the codes of `V`, with a Σ₁ presentation by default.
An ordinary first-order formula may also use parameters from the current model. -/
structure IntLogic (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (Presentation : Type := 𝚺ᴬ₁.Semisentence 1) [ProvabilityPresentation V Presentation] where
  D : Presentation
  S : EqLogic V
  codes_eq : S.toCodes = codes
  prov_iff (x : V) : S.Prov x ↔ ProvabilityPresentation.eval D x
  E_eq (a b : V) : S.E a b = ceqv a b
  ok_iff (x : V) : S.ok x ↔ x ≠ rlab 0

namespace IntLogic
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
  {Presentation : Type} [ProvabilityPresentation V Presentation] (L : IntLogic V Presentation)

/-- Provability. -/
def Pr (x : V) : Prop := ProvabilityPresentation.eval L.D x

instance pr_definable_full : ℒₒᵣ-predicate L.Pr := ProvabilityPresentation.definable L.D

instance pr_definable (L : IntLogic V) : 𝚺ᴬ₁-Predicate L.Pr := evalb_definable L.D

lemma pr_iff (x : V) : L.Pr x ↔ L.S.Prov x := (L.prov_iff x).symm

@[simp] lemma s_imp (a b : V) : L.S.imp a b = imp a b := by
  rw [show L.S.imp = L.S.toCodes.imp from rfl, L.codes_eq]; rfl
@[simp] lemma s_mem (a b : V) : L.S.mem a b = mem a b := by
  rw [show L.S.mem = L.S.toCodes.mem from rfl, L.codes_eq]; rfl
@[simp] lemma s_eq (a b : V) : L.S.eq a b = eqc a b := by
  rw [show L.S.eq = L.S.toCodes.eq from rfl, L.codes_eq]; rfl
@[simp] lemma s_all (x a : V) : L.S.all x a = all x a := by
  rw [show L.S.all = L.S.toCodes.all from rfl, L.codes_eq]; rfl
@[simp] lemma s_bot : L.S.bot = (1 : V) := by
  rw [show L.S.bot = L.S.toCodes.bot from rfl, L.codes_eq]; rfl
@[simp] lemma s_neg (a : V) : L.S.neg a = cneg a := by simp [Codes.neg, cneg]
@[simp] lemma s_and (a b : V) : L.S.and a b = cand a b := by simp [Codes.and, cand, cneg]
@[simp] lemma s_or (a b : V) : L.S.or a b = cor a b := by simp [Codes.or, cor, cneg]
@[simp] lemma s_ex (x a : V) : L.S.ex x a = cex x a := by simp [Codes.ex, cex, cneg]
@[simp] lemma s_E (a b : V) : L.S.E a b = ceqv a b := L.E_eq a b
@[simp] lemma s_iff (a b : V) : L.S.iff a b = ciff a b := by
  simp [Codes.iff, ciff, Codes.and, cand, cneg]

end IntLogic

/-! ## Induction on formulas in models of PA -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem uformula_induction (Γ : SigmaPiDelta) (s : ℕ) {P : V → Prop} (hP : Γᴬ_[s + 1]-Predicate P)
    (hrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^rel k r v))
    (hnrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^nrel k r v))
    (hverum : P ^⊤) (hfalsum : P ^⊥)
    (hand : ∀ p q, IsUFormula L p → IsUFormula L q → P p → P q → P (p ^⋏ q))
    (hor : ∀ p q, IsUFormula L p → IsUFormula L q → P p → P q → P (p ^⋎ q))
    (hall : ∀ p, IsUFormula L p → P p → P (^∀ p))
    (hexs : ∀ p, IsUFormula L p → P p → P (^∃ p)) :
    ∀ p, IsUFormula L p → P p := by
  have hQ : Γᴬ_[s + 1].DefinablePred (fun p : V => IsUFormula L p → P p) :=
    .imp (IsUFormula.definable' (L := L) Γ.alt s) hP
  refine InductionOnHierarchy.order_induction_sigma Γ (s + 1) hQ ?_
  intro p ih hp
  rcases hp.case with ⟨k, r, v, hr, hv, rfl⟩ | ⟨k, r, v, hr, hv, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩
  · exact hrel k r v hr hv
  · exact hnrel k r v hr hv
  · exact hverum
  · exact hfalsum
  · exact hand p₁ p₂ h₁ h₂ (ih p₁ (by simp) h₁) (ih p₂ (by simp) h₂)
  · exact hor p₁ p₂ h₁ h₂ (ih p₁ (by simp) h₁) (ih p₂ (by simp) h₂)
  · exact hall p₁ h₁ (ih p₁ (by simp) h₁)
  · exact hexs p₁ h₁ (ih p₁ (by simp) h₁)

end

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem uformula_induction_full {P : V → Prop} (defined : ℒₒᵣ-predicate P)
    (hrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^rel k r v))
    (hnrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^nrel k r v))
    (hverum : P ^⊤) (hfalsum : P ^⊥)
    (hand : ∀ p q, IsUFormula L p → IsUFormula L q → P p → P q → P (p ^⋏ q))
    (hor : ∀ p q, IsUFormula L p → IsUFormula L q → P p → P q → P (p ^⋎ q))
    (hall : ∀ p, IsUFormula L p → P p → P (^∀ p))
    (hexs : ∀ p, IsUFormula L p → P p → P (^∃ p)) :
    ∀ p, IsUFormula L p → P p := by
  have invariant : ℒₒᵣ-predicate (fun p : V => IsUFormula L p → P p) := by
    letI := defined
    definability
  refine OpenTuring.ArithmeticModel.order_induction invariant ?_
  intro p ih hp
  rcases hp.case with ⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ | rfl | rfl |
    ⟨p,q,h₁,h₂,rfl⟩ | ⟨p,q,h₁,h₂,rfl⟩ | ⟨p,h₁,rfl⟩ | ⟨p,h₁,rfl⟩
  · exact hrel k r v hr hv
  · exact hnrel k r v hr hv
  · exact hverum
  · exact hfalsum
  · exact hand p q h₁ h₂ (ih p (by simp) h₁) (ih q (by simp) h₂)
  · exact hor p q h₁ h₂ (ih p (by simp) h₁) (ih q (by simp) h₂)
  · exact hall p h₁ (ih p (by simp) h₁)
  · exact hexs p h₁ (ih p (by simp) h₁)

end

end OpenTuring.Internal.Tait
