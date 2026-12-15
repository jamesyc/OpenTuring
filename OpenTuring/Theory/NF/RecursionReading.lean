module
public import OpenTuring.Theory.NF.PrimitiveRecursion

/-! An exact relational reading of the total primitive-recursion function,
including its specified value outside the internal natural domain. -/
@[expose] public section
namespace OpenTuring.Theory.NF.NaturalSystem
variable {V : Type u} {E : V → V → Prop}
variable (natural : NaturalSystem E) (model : SetModel E)
variable {base : V → V} {step : V → V → V}
variable (baseDefined : Definable E (fun _ : Fin 2 => 0) (fun args => base (args 0) = args 1))
variable (stepDefined : Definable E (fun _ : Fin 3 => 0) (fun args => step (args 0) (args 1) = args 2))

theorem recurse_eq_iff (parameter n x : V) :
    natural.recurse model baseDefined stepDefined parameter n = x ↔
      (E n natural.domain ∧ natural.Iteration (base := base) (step := step) parameter n x) ∨
        (¬E n natural.domain ∧ natural.zero = x) := by
  by_cases member : E n natural.domain
  · simp only [member, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun same => same ▸ natural.recurse_spec model baseDefined stepDefined parameter member,
      natural.recurse_eq model baseDefined stepDefined member⟩
  · simp [recurse,member]

end OpenTuring.Theory.NF.NaturalSystem
