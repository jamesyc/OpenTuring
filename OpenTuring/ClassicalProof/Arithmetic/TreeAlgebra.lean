/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Definability

/-! Definable internal tree data and local relational laws over an arbitrary
arithmetic signature. No induction or total recursion is assumed here. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM

/-- Definable recursive shapes and child selectors for one internal coding.
Codes in neither recursive shape are leaves. Unary nodes recurse through `right`. -/
structure TreeShape (M : Type*) [PAStructure M] where
  isBinary : PAM M → Prop
  isUnary : PAM M → Prop
  disjoint : ∀ c, isBinary c → isUnary c → False
  left : PAM M → PAM M
  right : PAM M → PAM M
  left_lt : ∀ c, isBinary c → left c < c
  right_lt : ∀ c, isBinary c ∨ isUnary c → right c < c
  isBinary_def : ∀ {k : ℕ} {fc : (Fin k → PAM M) → PAM M},
    PAFunN k fc → PADefN k (fun xs ↦ isBinary (fc xs))
  isUnary_def : ∀ {k : ℕ} {fc : (Fin k → PAM M) → PAM M},
    PAFunN k fc → PADefN k (fun xs ↦ isUnary (fc xs))
  left_fun : ∀ {k : ℕ} {fc : (Fin k → PAM M) → PAM M},
    PAFunN k fc → PAFunN k (fun xs ↦ left (fc xs))
  right_fun : ∀ {k : ℕ} {fc : (Fin k → PAM M) → PAM M},
    PAFunN k fc → PAFunN k (fun xs ↦ right (fc xs))

/-- A definable interpretation of one internal tree coding. The auxiliary
argument may change independently at each child. -/
structure TreeAlgebra (M : Type*) [PAStructure M] extends TreeShape M where
  childArg : PAM M → PAM M → PAM M → PAM M
  leaf : PAM M → PAM M → PAM M
  binary : PAM M → PAM M → PAM M → PAM M → PAM M
  unary : PAM M → PAM M → PAM M → PAM M
  childArg_fun : ∀ {k : ℕ} {fc fa child : (Fin k → PAM M) → PAM M},
    PAFunN k fc → PAFunN k fa → PAFunN k child →
      PAFunN k (fun xs ↦ childArg (fc xs) (fa xs) (child xs))
  leaf_fun : ∀ {k : ℕ} {fc fa : (Fin k → PAM M) → PAM M},
    PAFunN k fc → PAFunN k fa → PAFunN k (fun xs ↦ leaf (fc xs) (fa xs))
  binary_fun : ∀ {k : ℕ} {fc fa fl fr : (Fin k → PAM M) → PAM M},
    PAFunN k fc → PAFunN k fa → PAFunN k fl → PAFunN k fr →
      PAFunN k (fun xs ↦ binary (fc xs) (fa xs) (fl xs) (fr xs))
  unary_fun : ∀ {k : ℕ} {fc fa fr : (Fin k → PAM M) → PAM M},
    PAFunN k fc → PAFunN k fa → PAFunN k fr →
      PAFunN k (fun xs ↦ unary (fc xs) (fa xs) (fr xs))

namespace TreeAlgebra
variable {M : Type*} [PAStructure M]

/-- One algebra step, with recursive results supplied by a lookup relation. -/
def Step (S : TreeAlgebra M) (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  (¬ S.isBinary c ∧ ¬ S.isUnary c ∧ res = S.leaf c arg) ∨
  (S.isBinary c ∧ ∃ l r, L (S.left c) (S.childArg c arg (S.left c)) l ∧
    L (S.right c) (S.childArg c arg (S.right c)) r ∧ res = S.binary c arg l r) ∨
  (S.isUnary c ∧ ∃ r, L (S.right c) (S.childArg c arg (S.right c)) r ∧
    res = S.unary c arg r)

theorem monotone (S : TreeAlgebra M)
    {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (lookup : ∀ child a r, child < c → L₁ child a r → L₂ child a r)
    (step : S.Step L₁ c arg res) : S.Step L₂ c arg res := by
  rcases step with leaf | ⟨binary, l, r, left, right, output⟩ | ⟨unary, r, right, output⟩
  · exact Or.inl leaf
  · exact Or.inr (Or.inl ⟨binary, l, r, lookup _ _ _ (S.left_lt c binary) left,
      lookup _ _ _ (S.right_lt c (Or.inl binary)) right, output⟩)
  · exact Or.inr (Or.inr ⟨unary, r, lookup _ _ _ (S.right_lt c (Or.inr unary)) right, output⟩)

theorem deterministic (S : TreeAlgebra M)
    {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (lookup : ∀ child a x y, child < c → L₁ child a x → L₂ child a y → x = y)
    (first : S.Step L₁ c arg r₁) (second : S.Step L₂ c arg r₂) : r₁ = r₂ := by
  rcases first with ⟨notBinary, notUnary, rfl⟩ | ⟨binary, l, r, hl, hr, rfl⟩ |
    ⟨unary, r, hr, rfl⟩
  · rcases second with ⟨_, _, output⟩ | ⟨binary, _⟩ | ⟨unary, _⟩
    · exact output.symm
    · exact (notBinary binary).elim
    · exact (notUnary unary).elim
  · rcases second with ⟨notBinary, _, _⟩ | ⟨_, l', r', hl', hr', rfl⟩ | ⟨unary, _⟩
    · exact (notBinary binary).elim
    · rw [lookup _ _ _ _ (S.left_lt c binary) hl hl',
        lookup _ _ _ _ (S.right_lt c (Or.inl binary)) hr hr']
    · exact (S.disjoint c binary unary).elim
  · rcases second with ⟨_, notUnary, _⟩ | ⟨binary, _⟩ | ⟨_, r', hr', rfl⟩
    · exact (notUnary unary).elim
    · exact (S.disjoint c binary unary).elim
    · rw [lookup _ _ _ _ (S.right_lt c (Or.inr unary)) hr hr']

end TreeAlgebra
end OpenTuring.ClassicalProof.Arithmetic
