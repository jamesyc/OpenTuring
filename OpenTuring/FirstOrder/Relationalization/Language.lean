module
public import Foundation.FirstOrder.Tarski.Eq
@[expose] public section

namespace OpenTuring.FirstOrder.Relationalization
open FFL FFL.FirstOrder

/-- Replace each operation by its graph, with the output at position zero.
Formulas used by the internal interpretation then have only variable terms. -/
inductive GraphSymbol (L : Language) : Nat → Type where
  | relation {n : Nat} : L.Rel n → GraphSymbol L n
  | operation {n : Nat} : L.Func n → GraphSymbol L (n+1)

def GraphLanguage (L : Language) : Language := ⟨fun _ => Empty,GraphSymbol L⟩

instance {L : Language} [L.Eq] : (GraphLanguage L).Eq := ⟨.relation (Language.Eq.eq (L := L))⟩

/-- The leading argument is the output. Inputs retain their order via `Fin.succ`. -/
def outputPosition (arity : Nat) : Fin (arity+1) := 0

variable {L : Language}

instance [L.DecidableEq] (n : Nat) : DecidableEq (GraphSymbol L n) := fun a b => by
  cases a <;> cases b
  · rename_i a b
    exact decidable_of_iff (a = b) (by simp)
  · exact isFalse (by intro eq; cases eq)
  · exact isFalse (by intro eq; cases eq)
  · rename_i a b
    exact decidable_of_iff (a = b) (by simp)

@[instance_reducible] def graphStructure {A : Type*} [Tarski.Structure L A] :
    Tarski.Structure (GraphLanguage L) A where
  func {_} symbol _ := symbol.elim
  rel {k} symbol assignment := match (show GraphSymbol L k from symbol) with
    | .relation r => Tarski.Structure.rel (L := L) r assignment
    | .operation f => assignment (outputPosition _) = Tarski.Structure.func (L := L) f (fun i => assignment i.succ)

theorem graphStructure_eq [L.Eq] {A : Type*} [Tarski.Structure L A] [Tarski.Structure.Eq L A] :
    letI := graphStructure (L := L) (A := A)
    Tarski.Structure.Eq (GraphLanguage L) A := by
  letI := graphStructure (L := L) (A := A)
  exact ⟨fun a b => Tarski.Structure.Eq.eq (L := L) a b⟩

end OpenTuring.FirstOrder.Relationalization
