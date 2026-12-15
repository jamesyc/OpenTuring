module
public import OpenTuring.SetTheory.Classes.ClassWellOrder
public import OpenTuring.SetTheory.Classes.PreparationSyntax

/-! Component classes of a represented selection of ordered pairs. The
construction is finite class comprehension, not a class choice principle.
-/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

def SelectedFirst (selection : A) (anchor value : V) : Prop :=
  ∃other code, OrderedPair N.mem value other code ∧ N.square.rel selection anchor code

def SelectedSecond (selection : A) (anchor value : V) : Prop :=
  ∃other code, OrderedPair N.mem other value code ∧ N.square.rel selection anchor code

theorem selectedFirst_def (selection : A) {d i j : Nat} (hi : i < d) (hj : j < d) :
    N.square.Definable d (fun env => N.SelectedFirst selection (env i) (env j)) :=
  Definable.ex (Definable.ex
    ((Definable.orderedPair (N := N) (n := d+2) (i := j+2) (j := 1) (k := 0)
      (by omega) (by omega) (by omega)).and
        (Definable.atom (S := N.square) selection (n := d+2) (i := i+2) (j := 0)
          (by omega) (by omega))))

theorem selectedSecond_def (selection : A) {d i j : Nat} (hi : i < d) (hj : j < d) :
    N.square.Definable d (fun env => N.SelectedSecond selection (env i) (env j)) :=
  Definable.ex (Definable.ex
    ((Definable.orderedPair (N := N) (n := d+2) (i := 1) (j := j+2) (k := 0)
      (by omega) (by omega) (by omega)).and
        (Definable.atom (S := N.square) selection (n := d+2) (i := i+2) (j := 0)
          (by omega) (by omega))))

theorem pairSelection_components (closed : N.ClassComprehension) (selection : A) :
    ∃first second, (∀anchor value, N.square.rel first anchor value ↔ N.SelectedFirst selection anchor value) ∧
      (∀anchor value, N.square.rel second anchor value ↔ N.SelectedSecond selection anchor value) := by
  obtain ⟨first,firstReading⟩ := closed.binary
    (N.selectedFirst_def selection (d := 2) (i := 0) (j := 1) (by decide) (by decide))
  obtain ⟨second,secondReading⟩ := closed.binary
    (N.selectedSecond_def selection (d := 2) (i := 0) (j := 1) (by decide) (by decide))
  exact ⟨first,second,firstReading,secondReading⟩

theorem selectedFirst_unique {selection : A} {anchor first second : V}
    (unique : ∀a b, N.square.rel selection anchor a → N.square.rel selection anchor b → a = b)
    (left : N.SelectedFirst selection anchor first) (right : N.SelectedFirst selection anchor second) :
    first = second := by
  obtain ⟨other,code,pair,chosen⟩ := left
  obtain ⟨other',code',pair',chosen'⟩ := right
  have same := unique code code' chosen chosen'
  subst code'
  exact (OpenTuring.Logic.FirstOrder.Internal.orderedPair_injective pair pair').1

theorem selectedSecond_unique {selection : A} {anchor first second : V}
    (unique : ∀a b, N.square.rel selection anchor a → N.square.rel selection anchor b → a = b)
    (left : N.SelectedSecond selection anchor first) (right : N.SelectedSecond selection anchor second) :
    first = second := by
  obtain ⟨other,code,pair,chosen⟩ := left
  obtain ⟨other',code',pair',chosen'⟩ := right
  have same := unique code code' chosen chosen'
  subst code'
  exact (OpenTuring.Logic.FirstOrder.Internal.orderedPair_injective pair pair').2

end OpenTuring.SquareRepresentation.SquareContext
