module
public import OpenTuring.Logic.StratifiedDefinitions

/-! Homogeneous relation predicates can be placed at any common input level.
Only their explicit stratification witnesses are shifted and renamed. -/
@[expose] public section
namespace OpenTuring.Theory.NF.Definable
variable {V : Type u} {E : V → V → Prop}

theorem binaryRelation {R : V → V → Prop} {n : Nat} {types : Fin n → Int}
    (defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (x y : Fin n) (same : types x = types y) :
    Definable E types (fun args => R (args x) (args y)) := by
  have renamed := (defined.translate (types x)).rename types (Fin.cases x (fun _ => y)) (by
    intro i
    cases i using Fin.cases with
    | zero => change types x = 0 + types x; omega
    | succ i => change types y = 0 + types x; omega)
  exact renamed.congr (fun _ => Iff.rfl)

theorem unaryPredicate {P : V → Prop} {n : Nat} {types : Fin n → Int}
    (defined : Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0)))
    (x : Fin n) : Definable E types (fun args => P (args x)) := by
  have renamed := (defined.translate (types x)).rename types (fun _ => x) (by
    intro i; change types x = 0 + types x; omega)
  exact renamed.congr (fun _ => Iff.rfl)

end OpenTuring.Theory.NF.Definable
