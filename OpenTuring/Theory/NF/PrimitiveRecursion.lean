module
public import OpenTuring.Theory.NF.Iteration

/-! The total function extracted from the least internal iteration graph.
Its homogeneous graph and recursion equations are proved from the graph
construction, including at nonstandard internal natural numbers. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E : V → V → Prop}

namespace NaturalSystem
variable (natural : NaturalSystem E) (model : SetModel E)
  {base : V → V} {step : V → V → V}
  (baseDefined : Definable E (fun _ : Fin 2 => 0) (fun args => base (args 0) = args 1))
  (stepDefined : Definable E (fun _ : Fin 3 => 0) (fun args => step (args 0) (args 1) = args 2))

noncomputable def recurse (parameter n : V) : V := by
  classical
  exact if member : E n natural.domain then
    (natural.iteration_total model baseDefined stepDefined parameter n member).choose
  else natural.zero

theorem recurse_spec (parameter : V) {n : V} (member : E n natural.domain) :
    natural.Iteration (base := base) (step := step) parameter n
      (natural.recurse model baseDefined stepDefined parameter n) := by
  unfold recurse
  rw [dite_eq_left member]
  exact (natural.iteration_total model baseDefined stepDefined parameter n member).choose_spec

theorem recurse_eq {parameter n x : V} (member : E n natural.domain)
    (iteration : natural.Iteration (base := base) (step := step) parameter n x) :
    natural.recurse model baseDefined stepDefined parameter n = x :=
  natural.iteration_unique model baseDefined stepDefined parameter n member _ _
    (natural.recurse_spec model baseDefined stepDefined parameter member) iteration

theorem recurse_zero (parameter : V) :
    natural.recurse model baseDefined stepDefined parameter natural.zero = base parameter :=
  natural.recurse_eq model baseDefined stepDefined natural.zero_mem (Iterates.first parameter)

theorem recurse_succ (parameter : V) {n : V} (member : E n natural.domain) :
    natural.recurse model baseDefined stepDefined parameter (natural.succ n) =
      step parameter (natural.recurse model baseDefined stepDefined parameter n) :=
  natural.recurse_eq model baseDefined stepDefined (natural.succ_mem n member)
    ((natural.recurse_spec model baseDefined stepDefined parameter member).next member)

theorem recurse_defined : Definable E (fun _ : Fin 3 => 0)
    (fun args => natural.recurse model baseDefined stepDefined (args 0) (args 1) = args 2) := by
  letI := model.nonempty
  have member : Definable E (fun _ : Fin 3 => 0) (fun args => E (args 1) natural.domain) :=
    Definable.mem_parameter 1 natural.domain
  have zero : Definable E (fun _ : Fin 3 => 0) (fun args => args 2 = natural.zero) :=
    Definable.eq_parameter 2 natural.zero
  have relation := natural.iteration_defined baseDefined stepDefined
  apply ((member.and relation).or (member.not.and zero)).congr
  intro args
  constructor
  · rintro (⟨member, iteration⟩ | ⟨outside, same⟩)
    · exact natural.recurse_eq model baseDefined stepDefined member iteration
    · simpa only [recurse, dite_eq_right outside] using same.symm
  · intro same
    by_cases member : E (args 1) natural.domain
    · exact .inl ⟨member, same ▸ natural.recurse_spec model baseDefined stepDefined (args 0) member⟩
    · exact .inr ⟨member, (by simpa only [recurse, dite_eq_right member] using same.symm)⟩

/-- Preservation by recursion uses only stratified induction on the internal
domain. The predicate may refer to fixed parameters. -/
theorem recurse_preserves {P : V → Prop}
    (defined : Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0)))
    (parameter : V) (initial : P (base parameter))
    (advance : ∀ x, P x → P (step parameter x)) :
    ∀ n, E n natural.domain → P (natural.recurse model baseDefined stepDefined parameter n) := by
  have function : Definable E (fun _ : Fin 2 => 0)
      (fun args => natural.recurse model baseDefined stepDefined parameter (args 0) = args 1) :=
    (natural.recurse_defined model baseDefined stepDefined).fix_first parameter
  have value : Definable E (Fin.cases 0 (fun _ : Fin 1 => 0))
      (fun args => natural.recurse model baseDefined stepDefined parameter (args 1) = args 0) :=
    function.unary 1 0 rfl
  have property : Definable E (Fin.cases 0 (fun _ : Fin 1 => 0)) (fun args => P (args 0)) := by
    have h := defined.rename (Fin.cases 0 (fun _ : Fin 1 => 0)) (fun _ => 0) (by decide)
    exact h.congr (fun _ => Iff.rfl)
  have predicate := value.substitute
    (f := fun args => natural.recurse model baseDefined stepDefined parameter (args 0))
    (P := fun value _ => P value) property
  apply natural.induction (fun n => P (natural.recurse model baseDefined stepDefined parameter n)) predicate
  · rw [natural.recurse_zero model baseDefined stepDefined]
    exact initial
  · intro n member property
    rw [natural.recurse_succ model baseDefined stepDefined parameter member]
    exact advance _ property

end NaturalSystem
end OpenTuring.Theory.NF
