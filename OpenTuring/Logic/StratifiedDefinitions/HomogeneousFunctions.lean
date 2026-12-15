module
public import OpenTuring.Logic.StratifiedDefinitions.FunctionSubstitution

/-! Homogeneous function graphs and their semantic composition. Every
operation below builds a membership formula with an explicit stratification
witness; no new function symbols are introduced. -/
@[expose] public section

namespace OpenTuring.Theory.NF
variable {V : Type u} {E : V → V → Prop}

def HomogeneousFunction {n : Nat} (E : V → V → Prop) (f : (Fin n → V) → V) : Prop :=
  Definable E (fun _ : Fin (n+1) => 0) (fun args => f (fun i => args i.succ) = args 0)

namespace HomogeneousFunction
variable {n m : Nat} {f g : (Fin n → V) → V}

theorem constant (value : V) : HomogeneousFunction (n := n) E (fun _ => value) :=
  (Definable.eq_parameter (E := E) (types := fun _ : Fin (n+1) => 0) 0 value).congr
    (fun _ => eq_comm)

theorem projection [Nonempty V] (i : Fin n) : HomogeneousFunction E (fun args => args i) :=
  Definable.eq i.succ 0 rfl

theorem rename (function : HomogeneousFunction E f) (sigma : Fin n → Fin m) :
    HomogeneousFunction E (fun args => f (fun i => args (sigma i))) := by
  have h := Definable.rename function (fun _ : Fin (m+1) => 0)
    (Fin.cases (0 : Fin (m+1)) (fun i => (sigma i).succ)) (fun _ => rfl)
  exact h.congr (fun _ => Iff.rfl)

theorem unary {operation : V → V} (function : HomogeneousFunction E f)
    (defined : Definable E (fun _ : Fin 2 => 0) (fun args => operation (args 0) = args 1)) :
    HomogeneousFunction E (fun args => operation (f args)) := by
  have input : Definable E (fun _ : Fin (n+2) => 0)
      (fun args => f (fun i => args i.succ.succ) = args 0) := by
    have h := Definable.rename function (fun _ : Fin (n+2) => 0)
      (Fin.cases (0 : Fin (n+2)) (fun i => i.succ.succ)) (fun _ => rfl)
    exact h.congr (fun _ => Iff.rfl)
  have output : Definable E (fun _ : Fin (n+2) => 0)
      (fun args => operation (args 0) = args (0 : Fin (n+1)).succ) :=
    defined.unary 0 (0 : Fin (n+1)).succ rfl
  exact input.homogeneous_substitute (f := fun args => f (fun i => args i.succ))
    (P := fun value args => operation value = args 0) output

theorem binary {operation : V → V → V} (first : HomogeneousFunction E f)
    (second : HomogeneousFunction E g)
    (defined : Definable E (fun _ : Fin 3 => 0) (fun args => operation (args 0) (args 1) = args 2)) :
    HomogeneousFunction E (fun args => operation (f args) (g args)) := by
  have firstInput : Definable E (fun _ : Fin (n+3) => 0)
      (fun args => f (fun i => args i.succ.succ.succ) = args 0) := by
    have h := Definable.rename first (fun _ : Fin (n+3) => 0)
      (Fin.cases (0 : Fin (n+3)) (fun i => i.succ.succ.succ)) (fun _ => rfl)
    exact h.congr (fun _ => Iff.rfl)
  have output : Definable E (fun _ : Fin (n+3) => 0)
      (fun args => operation (args 0) (args (0 : Fin (n+2)).succ) = args (0 : Fin (n+1)).succ.succ) :=
    defined.binary 0 (0 : Fin (n+2)).succ (0 : Fin (n+1)).succ.succ rfl rfl
  have firstApplied : Definable E (fun _ : Fin (n+2) => 0)
      (fun args => operation (f (fun i => args i.succ.succ)) (args 0) = args (0 : Fin (n+1)).succ) :=
    firstInput.homogeneous_substitute
      (f := fun args => f (fun i => args i.succ.succ))
      (P := fun value args => operation value (args 0) = args (0 : Fin (n+1)).succ) output
  have secondInput : Definable E (fun _ : Fin (n+2) => 0)
      (fun args => g (fun i => args i.succ.succ) = args 0) := by
    have h := Definable.rename second (fun _ : Fin (n+2) => 0)
      (Fin.cases (0 : Fin (n+2)) (fun i => i.succ.succ)) (fun _ => rfl)
    exact h.congr (fun _ => Iff.rfl)
  exact secondInput.homogeneous_substitute (f := fun args => g (fun i => args i.succ))
    (P := fun value args => operation (f (fun i => args i.succ)) value = args 0) firstApplied

theorem equal (first : HomogeneousFunction E f) (second : HomogeneousFunction E g) :
    Definable E (fun _ : Fin n => 0) (fun args => f args = g args) := by
  apply (first.and second).ex_first.congr
  intro args
  change (∃ value, f args = value ∧ g args = value) ↔ f args = g args
  exact ⟨fun ⟨value, left, right⟩ => left.trans right.symm,
    fun same => ⟨g args, same, rfl⟩⟩

theorem member (function : HomogeneousFunction E f) (set : V) :
    Definable E (fun _ : Fin n => 0) (fun args => E (f args) set) :=
  function.homogeneous_substitute (P := fun value _ => E value set) (Definable.mem_parameter 0 set)

end HomogeneousFunction
end OpenTuring.Theory.NF
