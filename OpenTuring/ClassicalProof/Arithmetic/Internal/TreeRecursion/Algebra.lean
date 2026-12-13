/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.TreeRecursion
public import OpenTuring.ClassicalProof.Arithmetic.TreeAlgebra

/-! Definable algebras for internal trees with leaves, binary nodes and unary nodes.
The caller supplies the coding and operations. All recursion is internal to the
arithmetic model, including trees and traces with nonstandard codes. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal

namespace TreeAlgebra
variable {M : Type*} [PAStructure M] [PAModel M]

/-- Every definable algebra supplies one bounded internal recursion specification. -/
noncomputable def toSpec (S : TreeAlgebra M) : TreeRecSpec M where
  Step := S.Step
  mono := S.monotone
  det := S.deterministic
  def3 := by
    let entry := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have he : PAFunN 3 entry := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hc := paFun_entryC he
    have ha := paFun_entryArg he
    have hr := paFun_entryRes he
    have hl := S.left_fun hc
    have hright := S.right_fun hc
    have hla := S.childArg_fun hc ha hl
    have hra := S.childArg_fun hc ha hright
    have leaf := paDef_and (paDef_not (S.isBinary_def hc))
      (paDef_and (paDef_not (S.isUnary_def hc)) (paDef_eq hr (S.leaf_fun hc ha)))
    have binary := paDef_and (S.isBinary_def hc)
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hc)) (paFun_weaken (paFun_weaken hl))
          (paFun_weaken (paFun_weaken hla)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hc)) (paFun_weaken (paFun_weaken hright))
            (paFun_weaken (paFun_weaken hra)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hr))
            (S.binary_fun (paFun_weaken (paFun_weaken hc)) (paFun_weaken (paFun_weaken ha))
              (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have unary := paDef_and (S.isUnary_def hc)
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hc) (paFun_weaken hright)
          (paFun_weaken hra) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hr)
          (S.unary_fun (paFun_weaken hc) (paFun_weaken ha) (paFun_proj (Fin.last 3))))))
    exact paDef_or leaf (paDef_or binary unary)
  step_ex c arg ih := by
    classical
    by_cases binary : S.isBinary c
    · obtain ⟨n₁, a₁, d₁, r₁, trace₁, last₁⟩ :=
        ih (S.left c) (S.left_lt c binary) (S.childArg c arg (S.left c))
      obtain ⟨n₂, a₂, d₂, r₂, trace₂, last₂⟩ :=
        ih (S.right c) (S.right_lt c (Or.inl binary)) (S.childArg c arg (S.right c))
      obtain ⟨n, a, d, res, trace, last, _⟩ := treeTrace_extend2 (Step := S.Step) S.monotone
        trace₁ last₁ trace₂ last₂ c arg (S.binary c arg r₁ r₂)
        (S.left_lt c binary) (S.right_lt c (Or.inl binary))
        (fun _ left right ↦ Or.inr (Or.inl ⟨binary, r₁, r₂, left, right, rfl⟩))
      exact ⟨n, a, d, res, trace, last⟩
    · by_cases unary : S.isUnary c
      · obtain ⟨n₁, a₁, d₁, r₁, trace₁, last₁⟩ :=
          ih (S.right c) (S.right_lt c (Or.inr unary)) (S.childArg c arg (S.right c))
        obtain ⟨n, a, d, res, trace, last, _⟩ := treeTrace_extend1 (Step := S.Step) S.monotone
          trace₁ last₁ c arg (S.unary c arg r₁) (S.right_lt c (Or.inr unary))
          (fun _ right ↦ Or.inr (Or.inr ⟨unary, r₁, right, rfl⟩))
        exact ⟨n, a, d, res, trace, last⟩
      · obtain ⟨n, a, d, res, trace, last, _⟩ := treeTrace_singleton (Step := S.Step) S.monotone c arg
          (S.leaf c arg) (Or.inl ⟨binary, unary, rfl⟩)
        exact ⟨n, a, d, res, trace, last⟩

theorem eval_leaf (S : TreeAlgebra M) {c : PAM M} (arg : PAM M)
    (notBinary : ¬ S.isBinary c) (notUnary : ¬ S.isUnary c) :
    S.toSpec.eval c arg = S.leaf c arg := by
  have step := S.toSpec.spec c arg
  rcases step with ⟨_, _, output⟩ | ⟨binary, _⟩ | ⟨unary, _⟩
  · exact output
  · exact (notBinary binary).elim
  · exact (notUnary unary).elim

theorem eval_binary (S : TreeAlgebra M) {c : PAM M} (arg : PAM M) (binary : S.isBinary c) :
    S.toSpec.eval c arg = S.binary c arg
      (S.toSpec.eval (S.left c) (S.childArg c arg (S.left c)))
      (S.toSpec.eval (S.right c) (S.childArg c arg (S.right c))) := by
  have step := S.toSpec.spec c arg
  rcases step with ⟨notBinary, _, _⟩ | ⟨_, l, r, left, right, output⟩ | ⟨unary, _⟩
  · exact (notBinary binary).elim
  · simpa only [← left.2, ← right.2] using output
  · exact (S.disjoint c binary unary).elim

theorem eval_unary (S : TreeAlgebra M) {c : PAM M} (arg : PAM M) (unary : S.isUnary c) :
    S.toSpec.eval c arg = S.unary c arg
      (S.toSpec.eval (S.right c) (S.childArg c arg (S.right c))) := by
  have step := S.toSpec.spec c arg
  rcases step with ⟨_, notUnary, _⟩ | ⟨binary, _⟩ | ⟨_, r, right, output⟩
  · exact (notUnary unary).elim
  · exact (S.disjoint c binary unary).elim
  · simpa only [← right.2] using output

end TreeAlgebra
end OpenTuring.ClassicalProof.Arithmetic
