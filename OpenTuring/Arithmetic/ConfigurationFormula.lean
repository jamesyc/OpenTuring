module
public import OpenTuring.Logic.ExpandedTemplates
public import OpenTuring.Logic.TapeFormulas
public import Mathlib.Data.Fin.VecNotation

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.FirstOrder.Expanded

universe u v
variable {Name : Type u} {V : Type v} {E G : V → V → Prop}

def configurationAt (q l r z : Argument Name) : Formula Name :=
  instantiateTemplate ⟨UncheckedSetFormula.configCode ⟨0,1,2⟩ 3 4,
    UncheckedSetFormula.scope_configCode (d := 4) (c := ⟨0,1,2⟩) (code := 3)
      (by simp [UncheckedSetFormula.inScope]) (by decide)⟩ ![q, l, r, z]

theorem configurationAt_scope {n : Nat} {q l r z : Argument Name}
    (hq : q.bound n) (hl : l.bound n) (hr : r.bound n) (hz : z.bound n) :
    Bound (configurationAt q l r z) n := by
  apply instantiateTemplate_scope
  exact Fin.cases hq (Fin.cases hl (Fin.cases hr (Fin.cases hz (fun i => i.elim0))))

theorem configurationAt_eval (names : Name → V) (q l r z : Argument Name) (env : Nat → V) :
    eval E G names (configurationAt q l r z) env ↔
      Internal.ConfigurationCode E ⟨q.value names env,l.value names env,r.value names env⟩ (z.value names env) := by
  have scope := UncheckedSetFormula.scope_configCode (d := 4) (c := ⟨0,1,2⟩) (code := 3)
    (by simp [UncheckedSetFormula.inScope]) (by decide)
  have bridge := (instantiateTemplate_eval (E := E) (G := G) _ ![q, l, r, z] names env).trans
    (UncheckedSetFormula.eval_scoped (UncheckedSetFormula.configCode ⟨0,1,2⟩ 3) scope
      (fun i => (![q, l, r, z] i).value names env) (env 0))
  exact bridge.trans (by simpa [ScopedFormula.extendEnv, UncheckedSetFormula.levelValue] using
    (UncheckedSetFormula.holds_configCode (E := E) (d := 4) (c := ⟨0,1,2⟩) (code := 3)
      (env := ScopedFormula.extendEnv (fun i => (![q, l, r, z] i).value names env) (env 0))
      (by simp [UncheckedSetFormula.inScope]) (by decide)))

end OpenTuring.Logic.FirstOrder.Expanded
