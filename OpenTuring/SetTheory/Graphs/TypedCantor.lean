module
public import OpenTuring.SetTheory.Cantorian.Basic
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Graphs

/-! The typed Cantor diagonal with only the capabilities it uses.
The powerset must contain the represented, guarded diagonal, not arbitrary
memberless objects. The singleton image and the injection graph are internal
objects. Neither object choice nor a reverse graph is needed. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Theory.NF (Definable)

variable {V : Type u} {E : V → V → Prop} {S : V → Prop} {a power image : V}

/-- For a type-preserving injection from subsets into singletons, select
the points absent from their putative preimages. The diagonal itself is
a guarded subset and thus has an image, giving a contradiction. -/
theorem powerset_not_injects_singletonImage
    (set_exists : ∀ {P : V → Prop}, Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0)) →
      ∃ d, S d ∧ ∀ x, E x d ↔ P x)
    (singleton_unique : ∀ {x p q : V}, Pair E x x p → Pair E x x q → p = q)
    (powerset_spec : ∀ x, E x power ↔ S x ∧ Subset E x a)
    (singletons_spec : SingletonImage E a image) :
    ¬Injects E power image := by
  letI : Nonempty V := ⟨a⟩
  rintro ⟨graph, injection⟩
  let types : Fin 3 → Int := Fin.cases 1 (Fin.cases 1 (fun _ => 0))
  have single : Definable E types (fun args => Pair E (args 2) (args 2) (args 1)) :=
    Definable.pair 2 2 1 rfl rfl
  have value : Definable E types (fun args => At E graph (args 0) (args 1)) :=
    Definable.graph_parameter 0 1 rfl graph
  have member : Definable E types (fun args => E (args 2) (args 0)) := Definable.mem 2 0 rfl
  have represented := (single.and (value.and member)).ex_first.ex_first
  have within : Definable E (fun _ : Fin 1 => 0) (fun args => E (args 0) a) :=
    Definable.mem_parameter 0 a
  have predicate := within.and represented.not
  obtain ⟨diagonal, setDiagonal, diagonalSpec⟩ := set_exists (P := fun x =>
    E x a ∧ ¬∃ singleton subset, Pair E x x singleton ∧ At E graph subset singleton ∧ E x subset) predicate
  have subset : Subset E diagonal a := fun x hx => ((diagonalSpec x).mp hx).1
  obtain ⟨singleton, atDiagonal, _⟩ := injection.functionOn.1 diagonal
    ((powerset_spec diagonal).mpr ⟨setDiagonal, subset⟩)
  obtain ⟨x, hx, singleSpec⟩ := (singletons_spec singleton).mp (injection.into _ _ atDiagonal)
  have self : E x diagonal ↔ ¬E x diagonal := by
    constructor
    · intro member _
      exact ((diagonalSpec x).mp member).2 ⟨singleton, diagonal, singleSpec, atDiagonal, member⟩
    · intro missing
      apply (diagonalSpec x).mpr
      refine ⟨hx, ?_⟩
      rintro ⟨otherSingleton, otherSet, otherSingle, otherValue, member⟩
      have sameSingleton := singleton_unique otherSingle singleSpec
      subst otherSingleton
      have sameSet := injection.unique otherSet diagonal singleton otherValue atDiagonal
      exact missing (sameSet ▸ member)
  have missing : ¬E x diagonal := fun h => self.mp h h
  exact missing (self.mpr missing)

end OpenTuring.SetTheory.Membership
