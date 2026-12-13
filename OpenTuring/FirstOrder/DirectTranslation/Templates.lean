module

public import Foundation.FirstOrder.Syntax.Classical.Operator
public import Foundation.FirstOrder.Syntax.Classical.BinderNotation

@[expose] public section
set_option autoImplicit true

namespace OpenTuring.FirstOrder

open FFL FFL.FirstOrder

/-- Templates interpreting a guest signature in a host signature with equality. -/
structure DirectTemplates (Host Guest : Language) where
  domain : Semiformula.Operator Host 1
  rel {k} : Guest.Rel k → Semiformula.Operator Host k
  func {k} : Guest.Func k → Semiformula.Operator Host (k + 1)

namespace DirectTemplates

variable {L₁ L₂ : Language} [L₁.Eq] (π : DirectTemplates L₁ L₂)

def fal (φ : Semiformula L₁ ξ (n + 1)) : Semiformula L₁ ξ n := ∀¹[π.domain.operator ![#0]] φ

def exs (φ : Semiformula L₁ ξ (n + 1)) : Semiformula L₁ ξ n := ∃¹[π.domain.operator ![#0]] φ


omit [L₁.Eq] in
@[simp] lemma neg_fal (φ : Semiformula L₁ ξ (n + 1)) : ∼(π.fal φ) = π.exs (∼φ) := by simp [fal, exs]

omit [L₁.Eq] in
@[simp] lemma neg_exs (φ : Semiformula L₁ ξ (n + 1)) : ∼(π.exs φ) = π.fal (∼φ) := by simp [fal, exs]

def varEqual : Semiterm L₂ ξ n → Semiformula L₁ ξ (n + 1)
  |                     #x => “z. z = #x.succ”
  |                     &x => “z. z = &x”
  | .func (arity := k) f v =>
    ∀¹^[k] (
      (Matrix.conj fun i ↦
        π.domain.operator ![#(i.addCast (n + 1))] ⋏
        Rew.subst (#(i.addCast (n + 1)) :> fun j ↦ #((j.addNat 1).addNat k)) ▹ varEqual (v i))
      🡒 (π.func f).operator
        (#((0 : Fin (n + 1)).addNat k) :> fun i ↦ #(i.addCast (n + 1)))
    )

def translateRel {k} (r : L₂.Rel k) (v : Fin k → Semiterm L₂ ξ n) : Semiformula L₁ ξ n :=
  ∀¹^[k] (
    (Matrix.conj fun i ↦
      π.domain.operator ![#(i.addCast n)] ⋏
      Rew.subst (#(i.addCast n) :> fun j ↦ #(j.addNat k)) ▹ π.varEqual (v i))
    🡒 (π.rel r).operator (fun i ↦ #(i.addCast n))
  )

def translateAux {n} : Semiformula L₂ ξ n → Semiformula L₁ ξ n
  | .rel r v  => π.translateRel r v
  | .nrel r v => ∼π.translateRel r v
  |         ⊤ => ⊤
  |         ⊥ => ⊥
  |     φ ⋏ ψ => translateAux φ ⋏ translateAux ψ
  |     φ ⋎ ψ => translateAux φ ⋎ translateAux ψ
  |      ∀¹ φ => π.fal (translateAux φ)
  |      ∃¹ φ => π.exs (translateAux φ)

lemma translateAux_neg {n : ℕ} (φ : Semiformula L₂ ξ n) :
    π.translateAux (∼φ) = ∼π.translateAux φ := by
  induction φ using Semiformula.rec' <;> simp [translateAux, *]

def translate : Semiformula L₂ ξ n →ˡᶜ Semiformula L₁ ξ n where
  toTr := π.translateAux
  map_top' := rfl
  map_bot' := rfl
  map_and' := fun _ _ ↦ rfl
  map_or' := fun _ _ ↦ rfl
  map_neg' := by simp [translateAux_neg]
  map_imply' := by simp [Semiformula.imp_eq, translateAux, translateAux_neg, ←Semiformula.neg_eq]

/-- The full-domain, unchanged-signature interpretation templates. -/
def identity (L : Language) [L.Eq] : DirectTemplates L L where
  domain := ⟨⊤⟩
  rel r := ⟨.rel r (#·)⟩
  func f := ⟨.rel Language.Eq.eq ![#0, .func f (fun i => #i.succ)]⟩

/-- Combine templates for guest → intermediate → host. The domain retains the outer guard. -/
def comp {L₃ : Language} (inner : DirectTemplates L₂ L₃) : DirectTemplates L₁ L₃ where
  domain := π.domain.and ⟨π.translate inner.domain.sentence⟩
  rel r := ⟨π.translate (inner.rel r).sentence⟩
  func f := ⟨π.translate (inner.func f).sentence⟩

end DirectTemplates

end OpenTuring.FirstOrder
