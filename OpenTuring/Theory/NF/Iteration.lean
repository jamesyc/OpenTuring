module
public import OpenTuring.Theory.NF.NaturalSystem
public import OpenTuring.Logic.StratifiedDefinitions.FunctionSubstitution
public import OpenTuring.Theory.NF.RelationGraph
public import OpenTuring.SetTheory.Membership.Iteration

/-! Homogeneous primitive recursion on a derived internal Peano domain. The
least iteration relation is definable uniformly in its initial parameter. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E : V → V → Prop}

namespace NaturalSystem
variable (natural : NaturalSystem E) {base : V → V} {step : V → V → V}

abbrev Iteration (parameter n x : V) : Prop :=
  Iterates E natural.domain natural.zero natural.succ base step parameter n x

theorem iteration_defined [Nonempty V]
    (baseDefined : Definable E (fun _ : Fin 2 => 0) (fun args => base (args 0) = args 1))
    (stepDefined : Definable E (fun _ : Fin 3 => 0) (fun args => step (args 0) (args 1) = args 2)) :
    Definable E (fun _ : Fin 3 => 0)
      (fun args => natural.Iteration (base := base) (step := step) (args 0) (args 1) (args 2)) := by
  let types : Fin 4 → Int := Fin.cases 3 (fun _ => 0)
  have seed : Definable E types (fun args => At E (args 0) natural.zero (base (args 1))) := by
    have value : Definable E (Fin.cases 0 types) (fun args => base (args 2) = args 0) :=
      baseDefined.unary 2 0 rfl
    have lookup : Definable E (Fin.cases 0 types) (fun args => At E (args 1) natural.zero (args 0)) :=
      Definable.graphAt_left_parameter 1 0 rfl natural.zero
    exact value.substitute (f := fun args => base (args 1))
      (P := fun value args => At E (args 0) natural.zero value) lookup
  let inner : Fin 6 → Int := Fin.cases 0 (Fin.cases 0 types)
  have member : Definable E inner (fun args => E (args 1) natural.domain) :=
    Definable.mem_parameter 1 natural.domain
  have before : Definable E inner (fun args => At E (args 2) (args 1) (args 0)) :=
    Definable.graphAt 2 1 0 rfl rfl
  have after : Definable E inner
      (fun args => At E (args 2) (natural.succ (args 1)) (step (args 3) (args 0))) := by
    have finalValue : Definable E (Fin.cases 0 inner)
        (fun args => step (args 4) (args 1) = args 0) := stepDefined.binary 4 1 0 rfl rfl
    have lookup : Definable E (Fin.cases 0 inner)
        (fun args => At E (args 3) (natural.succ (args 2)) (args 0)) := by
      have nextValue : Definable E (Fin.cases 0 (Fin.cases 0 inner))
          (fun args => natural.succ (args 3) = args 0) := natural.succ_defined.unary 3 0 rfl
      have lookup : Definable E (Fin.cases 0 (Fin.cases 0 inner))
          (fun args => At E (args 4) (args 0) (args 1)) := Definable.graphAt 4 0 1 rfl rfl
      exact nextValue.substitute (f := fun args => natural.succ (args 2))
        (P := fun value args => At E (args 3) value (args 0)) lookup
    exact finalValue.substitute (f := fun args => step (args 3) (args 0))
      (P := fun value args => At E (args 2) (natural.succ (args 1)) value) lookup
  have closed : Definable E types
      (fun args => IterationClosed E natural.domain natural.succ step (args 1) (args 0)) :=
    (member.imp (before.imp after)).all_first.all_first
  have target : Definable E types (fun args => At E (args 0) (args 2) (args 3)) :=
    Definable.graphAt 0 2 3 rfl rfl
  exact (seed.imp (closed.imp target)).all_first

theorem iteration_parameter_defined [Nonempty V]
    (baseDefined : Definable E (fun _ : Fin 2 => 0) (fun args => base (args 0) = args 1))
    (stepDefined : Definable E (fun _ : Fin 3 => 0) (fun args => step (args 0) (args 1) = args 2))
    (parameter : V) : Definable E (fun _ : Fin 2 => 0)
      (fun args => natural.Iteration (base := base) (step := step) parameter (args 0) (args 1)) :=
  (natural.iteration_defined baseDefined stepDefined).fix_first parameter

theorem iteration_oneStep (model : SetModel E)
    (baseDefined : Definable E (fun _ : Fin 2 => 0) (fun args => base (args 0) = args 1))
    (stepDefined : Definable E (fun _ : Fin 3 => 0) (fun args => step (args 0) (args 1) = args 2))
    (parameter n x : V) : natural.Iteration (base := base) (step := step) parameter n x ↔
      (n = natural.zero ∧ x = base parameter) ∨
      ∃ m y, E m natural.domain ∧ natural.Iteration (base := base) (step := step) parameter m y ∧
        natural.succ m = n ∧ step parameter y = x := by
  letI := model.nonempty
  let R : V → V → Prop := fun n x =>
    (n = natural.zero ∧ x = base parameter) ∨
    ∃ m y, E m natural.domain ∧ natural.Iteration (base := base) (step := step) parameter m y ∧
      natural.succ m = n ∧ step parameter y = x
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) := by
    have seed : Definable E (fun _ : Fin 2 => 0)
        (fun args => args 0 = natural.zero ∧ args 1 = base parameter) :=
      (Definable.eq_parameter 0 natural.zero).and (Definable.eq_parameter 1 (base parameter))
    have member : Definable E (fun _ : Fin 4 => 0) (fun args => E (args 1) natural.domain) :=
      Definable.mem_parameter 1 natural.domain
    have previous : Definable E (fun _ : Fin 4 => 0)
        (fun args => natural.Iteration (base := base) (step := step) parameter (args 1) (args 0)) := by
      have h := (natural.iteration_parameter_defined baseDefined stepDefined parameter).rename
        (fun _ : Fin 4 => 0) (Fin.cases (1 : Fin 4) (fun _ => 0)) (by decide)
      exact h.congr (fun _ => Iff.rfl)
    have index : Definable E (fun _ : Fin 4 => 0)
        (fun args => natural.succ (args 1) = args 2) := natural.succ_defined.unary 1 2 rfl
    have function : Definable E (fun _ : Fin 2 => 0)
        (fun args => step parameter (args 0) = args 1) := stepDefined.fix_first parameter
    have value : Definable E (fun _ : Fin 4 => 0)
        (fun args => step parameter (args 0) = args 3) := function.unary 0 3 rfl
    exact seed.or (member.and (previous.and (index.and value))).ex_first.ex_first
  have of_step : ∀ n x, R n x → natural.Iteration (base := base) (step := step) parameter n x := by
    intro n x result
    rcases result with ⟨rfl, rfl⟩ | ⟨m, y, hm, previous, rfl, rfl⟩
    · exact Iterates.first parameter
    · exact previous.next hm
  obtain ⟨graph, spec⟩ := model.relationGraph_exists defined
  constructor
  · intro iteration
    apply (spec.value model.pair_exists).mp
    apply iteration graph
    · exact (spec.value model.pair_exists).mpr (.inl ⟨rfl, rfl⟩)
    · intro m y member previous
      exact (spec.value model.pair_exists).mpr
        (.inr ⟨m, y, member, of_step m y ((spec.value model.pair_exists).mp previous), rfl, rfl⟩)
  · exact of_step n x

theorem iteration_zero_unique (model : SetModel E)
    (baseDefined : Definable E (fun _ : Fin 2 => 0) (fun args => base (args 0) = args 1))
    (stepDefined : Definable E (fun _ : Fin 3 => 0) (fun args => step (args 0) (args 1) = args 2))
    {parameter x : V} (iteration : natural.Iteration (base := base) (step := step) parameter natural.zero x) :
    x = base parameter := by
  rcases (natural.iteration_oneStep model baseDefined stepDefined _ _ _).mp iteration with
    seed | ⟨m, y, member, _, impossible, _⟩
  · exact seed.2
  · exact (natural.succ_ne_zero m member impossible).elim

theorem iteration_succ_inverse (model : SetModel E)
    (baseDefined : Definable E (fun _ : Fin 2 => 0) (fun args => base (args 0) = args 1))
    (stepDefined : Definable E (fun _ : Fin 3 => 0) (fun args => step (args 0) (args 1) = args 2))
    {parameter n x : V} (member : E n natural.domain)
    (iteration : natural.Iteration (base := base) (step := step) parameter (natural.succ n) x) :
    ∃ y, natural.Iteration (base := base) (step := step) parameter n y ∧ step parameter y = x := by
  rcases (natural.iteration_oneStep model baseDefined stepDefined _ _ _).mp iteration with
    seed | ⟨m, y, previousMember, previous, same, value⟩
  · exact (natural.succ_ne_zero n member seed.1).elim
  · have sameIndex := natural.succ_injective m n previousMember member same
    subst m
    exact ⟨y, previous, value⟩

theorem iteration_total (model : SetModel E)
    (baseDefined : Definable E (fun _ : Fin 2 => 0) (fun args => base (args 0) = args 1))
    (stepDefined : Definable E (fun _ : Fin 3 => 0) (fun args => step (args 0) (args 1) = args 2))
    (parameter : V) : ∀ n, E n natural.domain →
      ∃ x, natural.Iteration (base := base) (step := step) parameter n x := by
  letI := model.nonempty
  have body : Definable E (fun _ : Fin 2 => 0)
      (fun args => natural.Iteration (base := base) (step := step) parameter (args 1) (args 0)) := by
    have h := (natural.iteration_parameter_defined baseDefined stepDefined parameter).rename
      (fun _ : Fin 2 => 0) (Fin.cases (1 : Fin 2) (fun _ => 0)) (by decide)
    exact h.congr (fun _ => Iff.rfl)
  apply natural.induction (fun n => ∃ x, natural.Iteration (base := base) (step := step) parameter n x)
    body.ex_first ⟨base parameter, Iterates.first parameter⟩
  rintro n member ⟨x, previous⟩
  exact ⟨step parameter x, previous.next member⟩

theorem iteration_unique (model : SetModel E)
    (baseDefined : Definable E (fun _ : Fin 2 => 0) (fun args => base (args 0) = args 1))
    (stepDefined : Definable E (fun _ : Fin 3 => 0) (fun args => step (args 0) (args 1) = args 2))
    (parameter : V) : ∀ n, E n natural.domain → ∀ x y,
      natural.Iteration (base := base) (step := step) parameter n x →
      natural.Iteration (base := base) (step := step) parameter n y → x = y := by
  letI := model.nonempty
  have iteration := natural.iteration_parameter_defined baseDefined stepDefined parameter
  have first : Definable E (fun _ : Fin 3 => 0)
      (fun args => natural.Iteration (base := base) (step := step) parameter (args 2) (args 1)) := by
    have h := iteration.rename (fun _ : Fin 3 => 0) (Fin.cases (2 : Fin 3) (fun _ => 1)) (by decide)
    exact h.congr (fun _ => Iff.rfl)
  have second : Definable E (fun _ : Fin 3 => 0)
      (fun args => natural.Iteration (base := base) (step := step) parameter (args 2) (args 0)) := by
    have h := iteration.rename (fun _ : Fin 3 => 0) (Fin.cases (2 : Fin 3) (fun _ => 0)) (by decide)
    exact h.congr (fun _ => Iff.rfl)
  have equal : Definable E (fun _ : Fin 3 => 0) (fun args => args 1 = args 0) :=
    Definable.eq 1 0 rfl
  apply natural.induction (fun n => ∀ x y,
    natural.Iteration (base := base) (step := step) parameter n x →
    natural.Iteration (base := base) (step := step) parameter n y → x = y)
    (first.imp (second.imp equal)).all_first.all_first
  · intro x y hx hy
    exact (natural.iteration_zero_unique model baseDefined stepDefined hx).trans
      (natural.iteration_zero_unique model baseDefined stepDefined hy).symm
  · intro n member induction x y hx hy
    obtain ⟨x', hx', valueX⟩ := natural.iteration_succ_inverse model baseDefined stepDefined member hx
    obtain ⟨y', hy', valueY⟩ := natural.iteration_succ_inverse model baseDefined stepDefined member hy
    exact valueX.symm.trans ((congrArg (step parameter) (induction x' y' hx' hy')).trans valueY)

end NaturalSystem
end OpenTuring.Theory.NF
