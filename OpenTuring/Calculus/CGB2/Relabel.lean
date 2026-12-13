module
public import OpenTuring.Calculus.CGB2.Fold

/-! An internal relabeling can depend on the formula encoded by the label
itself. Recurse on both coordinates of every constructor, including atoms
of membership and inequality. No standardness of the codes is needed. -/
@[expose] public section
namespace OpenTuring.Calculus.CGB2
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic.Translation
variable {M : Type} [PAStructure M] [PAModel M]

structure Relabel (M : Type) [PAStructure M] where
  name : PAM M → PAM M → PAM M
  definable : ∀ {k} {f g : (Fin k → PAM M) → PAM M}, PAFunN k f → PAFunN k g →
    PAFunN k (fun xs => name (f xs) (g xs))

namespace Relabel
noncomputable section
variable (R : Relabel M)

def fold : Fold M where
  name := R.name
  atom := id
  imp := cIA _
  all := cQA _
  mem := cMA _
  neq := cEA _
  atom_fun h := h
  name_fun := R.definable
  imp_fun := paFun_cIA
  all_fun := paFun_cQA
  mem_fun := paFun_cMA
  neq_fun := paFun_cEA

abbrev formula := R.fold.formula
abbrev label := R.fold.label

theorem formula_defined {k} {f : (Fin k → PAM M) → PAM M} (h : PAFunN k f) :
    PAFunN k (fun xs => R.formula (f xs)) :=
  R.fold.formula_defined h

theorem atom {c : PAM M} (h : c < 4) : R.formula c = c :=
  R.fold.formula_atom h

theorem formula_cIA (x y : PAM M) :
    R.formula (cIA _ x y) = cIA _ (R.formula x) (R.formula y) := R.fold.formula_cIA x y

theorem formula_cQA (x y : PAM M) :
    R.formula (cQA _ x y) = cQA _ (R.label x) (R.formula y) := R.fold.formula_cQA x y

theorem formula_cMA (x y : PAM M) :
    R.formula (cMA _ x y) = cMA _ (R.label x) (R.label y) := R.fold.formula_cMA x y

theorem formula_cEA (x y : PAM M) :
    R.formula (cEA _ x y) = cEA _ (R.label x) (R.label y) := R.fold.formula_cEA x y

/-- Leave all labels unchanged, including labels encoding nonstandard formulas. -/
def identity : Relabel M where
  name x _ := x
  definable h _ := h

theorem identity_formula (x : PAM M) : identity.formula x = x := by
  have pred : PADef1 (fun a : PAM M => identity.formula a = a) :=
    paDef_eq (identity.formula_defined (paFun_proj 0)) (paFun_proj 0)
  exact codeA_induction pred (fun _ lt => identity.atom lt)
    (fun a b ha hb => by rw [identity.formula_cIA,ha,hb])
    (fun a b hb => by rw [identity.formula_cQA,hb]; rfl)
    (fun a b => by rw [identity.formula_cMA]; rfl)
    (fun a b => by rw [identity.formula_cEA]; rfl) x

end
end Relabel
end OpenTuring.Calculus.CGB2
