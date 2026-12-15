module
public import OpenTuring.Logic.StratifiedDefinitions

/-! Substitution of functions whose graphs have explicit stratification
witnesses. These lemmas add no function symbols to the membership language. -/
@[expose] public section

namespace OpenTuring.Theory.NF.Definable
variable {V : Type u} {E : V → V → Prop}

theorem fix_first {n : Nat} {types : Fin (n+1) → Int}
    {P : (Fin (n+1) → V) → Prop} (defined : Definable E types P) (value : V) :
    Definable E (fun i => types i.succ) (fun args => P (Fin.cases value args)) := by
  have h := defined.retype (Fin.cases (types 0) (fun i => types i.succ)) (by
    intro i
    cases i using Fin.cases <;> rfl)
  exact h.instantiate (types 0) value

theorem unary {f : V → V} {n : Nat} {types : Fin n → Int}
    (defined : Definable E (fun _ : Fin 2 => 0) (fun args => f (args 0) = args 1))
    (x y : Fin n) (same : types x = types y) :
    Definable E types (fun args => f (args x) = args y) := by
  have h := (defined.translate (types x)).rename types (Fin.cases x (fun _ => y)) (by
    intro i
    cases i using Fin.cases with
    | zero => change types x = 0 + types x; omega
    | succ i => change types y = 0 + types x; omega)
  exact h.congr (fun _ => Iff.rfl)

theorem binary {f : V → V → V} {n : Nat} {types : Fin n → Int}
    (defined : Definable E (fun _ : Fin 3 => 0) (fun args => f (args 0) (args 1) = args 2))
    (x y p : Fin n) (first : types x = types y) (second : types x = types p) :
    Definable E types (fun args => f (args x) (args y) = args p) := by
  have h := (defined.translate (types x)).rename types (Fin.cases x (Fin.cases y (fun _ => p))) (by
    intro i
    cases i using Fin.cases with
    | zero => change types x = 0 + types x; omega
    | succ i =>
      cases i using Fin.cases with
      | zero => change types y = 0 + types x; omega
      | succ i => change types p = 0 + types x; omega)
  exact h.congr (fun _ => Iff.rfl)

/-- Substitute a graph-defined value using an existential binder at its
specified type. The resulting formula stays in the membership language. -/
theorem substitute {n : Nat} {types : Fin n → Int} {t : Int}
    {f : (Fin n → V) → V} {P : V → (Fin n → V) → Prop}
    (function : Definable E (Fin.cases t types)
      (fun args => f (fun i => args i.succ) = args 0))
    (predicate : Definable E (Fin.cases t types)
      (fun args => P (args 0) (fun i => args i.succ))) :
    Definable E types (fun args => P (f args) args) := by
  apply (function.and predicate).ex_first.congr
  intro args
  change (∃ value, f args = value ∧ P value args) ↔ P (f args) args
  exact ⟨fun ⟨value, same, property⟩ => same.symm ▸ property,
    fun property => ⟨f args, rfl, property⟩⟩

theorem homogeneous_substitute {n : Nat}
    {f : (Fin n → V) → V} {P : V → (Fin n → V) → Prop}
    (function : Definable E (fun _ : Fin (n+1) => 0)
      (fun args => f (fun i => args i.succ) = args 0))
    (predicate : Definable E (fun _ : Fin (n+1) => 0)
      (fun args => P (args 0) (fun i => args i.succ))) :
    Definable E (fun _ : Fin n => 0) (fun args => P (f args) args) := by
  have function' := function.retype (Fin.cases 0 (fun _ : Fin n => 0)) (by
    intro i; cases i using Fin.cases <;> rfl)
  have predicate' := predicate.retype (Fin.cases 0 (fun _ : Fin n => 0)) (by
    intro i; cases i using Fin.cases <;> rfl)
  exact function'.substitute predicate'

/-- Pull back a homogeneous binary relation along a graph-defined function
in both coordinates. The two function values are separate bound variables. -/
theorem pullbackBinary {f : V → V} {R : V → V → Prop}
    (function : Definable E (fun _ : Fin 2 => 0) (fun args => f (args 0) = args 1))
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    Definable E (fun _ : Fin 2 => 0) (fun args => R (f (args 0)) (f (args 1))) := by
  have first : Definable E (fun _ : Fin 4 => 0) (fun args => f (args 2) = args 0) :=
    function.unary 2 0 rfl
  have lifted : Definable E (fun _ : Fin 4 => 0) (fun args => R (args 0) (args 1)) := by
    have h := relation.rename (fun _ : Fin 4 => 0) (Fin.cases 0 (fun _ => 1)) (fun _ => rfl)
    exact h.congr (fun _ => Iff.rfl)
  have applied : Definable E (fun _ : Fin 3 => 0) (fun args => R (f (args 1)) (args 0)) :=
    first.homogeneous_substitute (f := fun args => f (args 1))
      (P := fun value args => R value (args 0)) lifted
  have second : Definable E (fun _ : Fin 3 => 0) (fun args => f (args 2) = args 0) :=
    function.unary 2 0 rfl
  exact second.homogeneous_substitute (f := fun args => f (args 1))
    (P := fun value args => R (f (args 0)) value) applied

end OpenTuring.Theory.NF.Definable
