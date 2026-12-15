module

public import OpenTuring.Logic.StratifiedDefinitions.FunctionSubstitution
public import OpenTuring.Logic.Transposition

/-! Homogeneous definitions for a transposition and for simultaneous
substitution of two graph-defined functions. -/
@[expose] public section
namespace OpenTuring.Theory.NF.Definable
open OpenTuring.Logic
variable {V : Type u} {E : V → V → Prop} [DecidableEq V]

theorem transposition {n : Nat} {types : Fin n → Int} [Nonempty V]
    (a b : V) (x y : Fin n) (same : types x = types y) :
    Definable E types (fun args => Transposition.apply a b (args x) = args y) := by
  have first := (eq_parameter (E := E) (types := types) x a).and (eq_parameter y b)
  have second := (eq_parameter (E := E) (types := types) x b).and (eq_parameter y a)
  have rest := (eq_parameter (E := E) (types := types) x b).not.and (eq x y same)
  have later := (eq_parameter (E := E) (types := types) x a).not.and (second.or rest)
  apply (first.or later).congr
  intro args
  by_cases left : args x = a
  · have value : Transposition.apply a b (args x) = b := by rw [left, Transposition.first]
    rw [value]
    exact ⟨fun h => h.elim (fun h => h.2.symm) (fun h => False.elim (h.1 left)),
      fun h => .inl ⟨left, h.symm⟩⟩
  · by_cases right : args x = b
    · have value : Transposition.apply a b (args x) = a := by rw [right, Transposition.second]
      rw [value]
      constructor
      · rintro (⟨bad, _⟩ | ⟨_, (⟨_, sameValue⟩ | ⟨bad, _⟩)⟩)
        · exact False.elim (left bad)
        · exact sameValue.symm
        · exact False.elim (bad right)
      · exact fun h => .inr ⟨left, .inl ⟨right, h.symm⟩⟩
    · rw [Transposition.unchanged left right]
      constructor
      · rintro (⟨bad, _⟩ | ⟨_, (⟨bad, _⟩ | ⟨_, sameValue⟩)⟩)
        · exact False.elim (left bad)
        · exact False.elim (right bad)
        · exact sameValue
      · exact fun h => .inr ⟨left, .inr ⟨right, h⟩⟩

end OpenTuring.Theory.NF.Definable
