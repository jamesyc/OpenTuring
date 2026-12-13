module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.FormulaInduction
public import OpenTuring.ClassicalProof.Arithmetic.Internal.TreeRecursion.Algebra

/-! A definable fold for the four numerical constructors. Recurse on both coordinates of every constructor, including atoms
of membership and inequality. No standardness of the codes is needed. -/
@[expose] public section
namespace OpenTuring.Calculus.CGB2
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic.Translation
variable {M : Type} [PAStructure M] [PAModel M]

/-- Each constructor has an independently supplied interpretation.
A label may depend both on the original index and its recursive image. -/
structure Fold (M : Type) [PAStructure M] where
  name : PAM M → PAM M → PAM M
  atom : PAM M → PAM M
  imp : PAM M → PAM M → PAM M
  all : PAM M → PAM M → PAM M
  mem : PAM M → PAM M → PAM M
  neq : PAM M → PAM M → PAM M
  atom_fun : ∀ {k} {f : (Fin k → PAM M) → PAM M}, PAFunN k f →
    PAFunN k (fun xs => atom (f xs))
  name_fun : ∀ {k} {f g : (Fin k → PAM M) → PAM M}, PAFunN k f → PAFunN k g →
    PAFunN k (fun xs => name (f xs) (g xs))
  imp_fun : ∀ {k} {f g : (Fin k → PAM M) → PAM M}, PAFunN k f → PAFunN k g →
    PAFunN k (fun xs => imp (f xs) (g xs))
  all_fun : ∀ {k} {f g : (Fin k → PAM M) → PAM M}, PAFunN k f → PAFunN k g →
    PAFunN k (fun xs => all (f xs) (g xs))
  mem_fun : ∀ {k} {f g : (Fin k → PAM M) → PAM M}, PAFunN k f → PAFunN k g →
    PAFunN k (fun xs => mem (f xs) (g xs))
  neq_fun : ∀ {k} {f g : (Fin k → PAM M) → PAM M}, PAFunN k f → PAFunN k g →
    PAFunN k (fun xs => neq (f xs) (g xs))

namespace Fold
noncomputable section
open scoped Classical
variable (R : Fold M)

def left (c : PAM M) := fstC (PAM M) ((c-4)/4)
def right (c : PAM M) := sndC (PAM M) ((c-4)/4)

theorem left_def {n} {f : (Fin n → PAM M) → PAM M} (h : PAFunN n f) :
    PAFunN n (fun xs => left (f xs)) :=
  PAFunN.ofFinite ((pa_definableFun1_fstC pam_models_PA).comp
    (paFun_div (paFun_sub h (paFun_const 4)) (paFun_const 4)).toFinite)

theorem right_def {n} {f : (Fin n → PAM M) → PAM M} (h : PAFunN n f) :
    PAFunN n (fun xs => right (f xs)) :=
  PAFunN.ofFinite ((pa_definableFun1_sndC pam_models_PA).comp
    (paFun_div (paFun_sub h (paFun_const 4)) (paFun_const 4)).toFinite)

def algebra : TreeAlgebra M where
  isBinary c := 4 ≤ c
  isUnary c := c < c
  disjoint _ _ := lt_irrefl _
  left := left
  right := right
  left_lt _ := fstC_sub4_ltR
  right_lt c h := sndC_sub4_ltR (h.resolve_right (lt_irrefl c))
  isBinary_def h := paDef_le (paFun_const 4) h
  isUnary_def h := paDef_lt h h
  left_fun := left_def
  right_fun := right_def
  childArg _ _ _ := 0
  childArg_fun _ _ _ := paFun_const 0
  leaf c _ := R.atom c
  leaf_fun h _ := R.atom_fun h
  unary _ _ r := r
  unary_fun _ _ h := h
  binary c _ l r :=
    let t := (c-4)%4
    let x := R.name (left c) l
    let y := R.name (right c) r
    if t = 0 then R.imp l r else if t = 1 then R.all y l else
      if t = 2 then R.mem x y else R.neq x y
  binary_fun c _ l r :=
    let t := paFun_mod (paFun_sub c (paFun_const 4)) (paFun_const 4)
    let x := R.name_fun (left_def c) l
    let y := R.name_fun (right_def c) r
    paFun_ite (paDef_eq t (paFun_const 0)) (R.imp_fun l r)
      (paFun_ite (paDef_eq t (paFun_const 1)) (R.all_fun y l)
        (paFun_ite (paDef_eq t (paFun_const 2)) (R.mem_fun x y) (R.neq_fun x y)))

def formula (p : PAM M) := R.algebra.toSpec.eval p 0
def label (x : PAM M) := R.name x (R.formula x)

theorem formula_defined {k} {f : (Fin k → PAM M) → PAM M} (h : PAFunN k f) :
    PAFunN k (fun xs => R.formula (f xs)) :=
  R.algebra.toSpec.paFun_app h (paFun_const 0)

theorem formula_atom {c : PAM M} (h : c < 4) : R.formula c = R.atom c :=
  R.algebra.eval_leaf (c := c) 0 (not_le.mpr h) (lt_irrefl _)

private theorem node (x y t : PAM M) (lt : t < 4) :
    R.formula (4 * pairC (PAM M) x y + t + 4) =
      if t = 0 then R.imp (R.formula x) (R.formula y) else
      if t = 1 then R.all (R.label y) (R.formula x) else
      if t = 2 then R.mem (R.label x) (R.label y) else R.neq (R.label x) (R.label y) := by
  let z := 4 * pairC (PAM M) x y + t
  have dm := (div_mod_eq_iff (a := z) (b := 4) (q := pairC (PAM M) x y) (r := t) lt).mpr rfl
  have big : 4 ≤ z+4 := le_of_le_of_eq (le_add_right_pam 4 z) (add_comm _ _)
  change R.algebra.toSpec.eval (z+4) 0 = _
  rw [R.algebra.eval_binary (c := z+4) 0 big]
  simp only [algebra,left,right,add_sub_cancel_right_pam,dm.1,dm.2,
    pa_fstC_pairC pam_models_PA,pa_sndC_pairC pam_models_PA]
  rfl

theorem formula_cIA (x y : PAM M) :
    R.formula (cIA _ x y) = R.imp (R.formula x) (R.formula y) := by
  have small : (0 : PAM M) < 4 := by simpa using natCast_lt_iff (M := M).mpr (by decide : 0 < 4)
  rw [cIA_pam_eqR, show 4 * pairC (PAM M) x y + 4 =
    4 * pairC (PAM M) x y + 0 + 4 by ring, R.node _ _ _ small, ite_eq_left rfl]

theorem formula_cQA (x y : PAM M) :
    R.formula (cQA _ x y) = R.all (R.label x) (R.formula y) := by
  have small : (1 : PAM M) < 4 := by simpa using natCast_lt_iff (M := M).mpr (by decide : 1 < 4)
  rw [cQA_pam_eqR, show 4 * pairC (PAM M) y x + 5 =
    4 * pairC (PAM M) y x + 1 + 4 by ring, R.node _ _ _ small,
    ite_eq_right (by simpa using (natCast_inj_pam (M := M)).not.mpr (by decide : (1 : ℕ) ≠ 0) : (1 : PAM M) ≠ 0), ite_eq_left rfl]

theorem formula_cMA (x y : PAM M) :
    R.formula (cMA _ x y) = R.mem (R.label x) (R.label y) := by
  have small : (2 : PAM M) < 4 := by simpa using natCast_lt_iff (M := M).mpr (by decide : 2 < 4)
  rw [cMA_pam_eqR, show 4 * pairC (PAM M) x y + 6 =
    4 * pairC (PAM M) x y + 2 + 4 by ring, R.node _ _ _ small,
    ite_eq_right (by simpa using (natCast_inj_pam (M := M)).not.mpr (by decide : (2 : ℕ) ≠ 0) : (2 : PAM M) ≠ 0),
    ite_eq_right (by simpa using (natCast_inj_pam (M := M)).not.mpr (by decide : (2 : ℕ) ≠ 1) : (2 : PAM M) ≠ 1), ite_eq_left rfl]

theorem formula_cEA (x y : PAM M) :
    R.formula (cEA _ x y) = R.neq (R.label x) (R.label y) := by
  have small : (3 : PAM M) < 4 := by simpa using natCast_lt_iff (M := M).mpr (by decide : 3 < 4)
  rw [cEA_pam_eqR, show 4 * pairC (PAM M) x y + 7 =
    4 * pairC (PAM M) x y + 3 + 4 by ring, R.node _ _ _ small,
    ite_eq_right (by simpa using (natCast_inj_pam (M := M)).not.mpr (by decide : (3 : ℕ) ≠ 0) : (3 : PAM M) ≠ 0),
    ite_eq_right (by simpa using (natCast_inj_pam (M := M)).not.mpr (by decide : (3 : ℕ) ≠ 1) : (3 : PAM M) ≠ 1),
    ite_eq_right (by simpa using (natCast_inj_pam (M := M)).not.mpr (by decide : (3 : ℕ) ≠ 2) : (3 : PAM M) ≠ 2)]

end
end Fold
end OpenTuring.Calculus.CGB2
