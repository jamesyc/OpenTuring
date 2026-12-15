module
public import OpenTuring.Theory.ZF.Adapters.Membership
public import OpenTuring.Logic.NamedParameters
public import OpenTuring.Logic.SetGraphs

/-! Expand pure ZF schemas to formulas with named model parameters. -/
@[expose] public section

universe u
namespace OpenTuring.Logic.FirstOrder.ZFModel

open OpenTuring.Logic.Membership

variable {V : Type u} {E : V → V → Prop} (h : ZFModel E)
include h

theorem separation_binary {r : V → V → Prop}
    (definition : Expanded.Binary E (fun _ _ => False) r) (source anchor : V) :
    ∃ output, ∀ x, E x output ↔ E x source ∧ r x anchor := by
  obtain ⟨n,p,parameters,scope,meaning⟩ := Expanded.lower_binary E definition source
  obtain ⟨target, contents⟩ := h.separation_open (n := n + 1) scope (pushValue parameters anchor) source
  exact ⟨target, fun x => (contents x).trans (and_congr_right fun _ => meaning x anchor)⟩

theorem replacement_binary {r : V → V → Prop}
    (definition : Expanded.Binary E (fun _ _ => False) r)
    (functional : ∀ x y z, r x y → r x z → y = z) (source : V) :
    ∃ output, ∀ y, E y output ↔ ∃ x, E x source ∧ r x y := by
  obtain ⟨n,p,parameters,scope,meaning⟩ := Expanded.lower_binary E definition source
  obtain ⟨target, contents⟩ := h.replacement_open scope parameters
    (fun x y z hy hz => functional x y z ((meaning x y).mp hy) ((meaning x z).mp hz)) source
  exact ⟨target, fun y => (contents y).trans (exists_congr fun x => and_congr_right fun _ => meaning x y)⟩

theorem schemas : OpenTuring.SetTheory.Membership.Schemas E (Expanded.Binary E (fun _ _ => False)) :=
  ⟨fun _ => h.separation_binary, fun _ => h.replacement_binary⟩

end OpenTuring.Logic.FirstOrder.ZFModel
