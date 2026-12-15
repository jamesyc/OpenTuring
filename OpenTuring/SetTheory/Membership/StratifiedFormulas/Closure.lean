module
public import OpenTuring.Logic.StratifiedDefinitions
public import OpenTuring.SetTheory.Membership.Closure

/-! Stratified subset, closure, and generated-membership predicates.
This formula layer uses neither NF comprehension nor extensionality. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E R : V → V → Prop}

namespace Definable

theorem subset {n : Nat} {types : Fin n → Int} [Nonempty V]
    (a b : Fin n) (same : types a = types b) :
    Definable E types (fun args => Subset E (args a) (args b)) := by
  have first : Definable E (Fin.cases (types a - 1) types)
      (fun args => E (args 0) (args a.succ)) := mem 0 a.succ (by simp)
  have second : Definable E (Fin.cases (types a - 1) types)
      (fun args => E (args 0) (args b.succ)) := mem 0 b.succ (by simp [same])
  exact (all (types a - 1) (first.imp second)).congr (fun _ => Iff.rfl)

theorem subset_parameter {n : Nat} {types : Fin n → Int}
    [Nonempty V] (seed : V) (i : Fin n) :
    Definable E types (fun args => Subset E seed (args i)) := by
  have first : Definable E (Fin.cases (types i - 1) types)
      (fun args => E (args 0) seed) := mem_parameter 0 seed
  have second : Definable E (Fin.cases (types i - 1) types)
      (fun args => E (args 0) (args i.succ)) := mem 0 i.succ (by simp)
  exact (all (types i - 1) (first.imp second)).congr (fun _ => Iff.rfl)

theorem subset_to_parameter {n : Nat} {types : Fin n → Int}
    [Nonempty V] (i : Fin n) (target : V) :
    Definable E types (fun args => Subset E (args i) target) := by
  have first : Definable E (Fin.cases (types i - 1) types)
      (fun args => E (args 0) (args i.succ)) := mem 0 i.succ (by simp)
  have second : Definable E (Fin.cases (types i - 1) types)
      (fun args => E (args 0) target) := mem_parameter 0 target
  exact (all (types i - 1) (first.imp second)).congr (fun _ => Iff.rfl)

/-- A homogeneous relation may be used at any common type below the set's type. -/
theorem relationClosed {n : Nat} {types : Fin n → Int} [Nonempty V]
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (i : Fin n) : Definable E types (fun args => RelationClosed E R (args i)) := by
  let t := types i - 1
  let inner : Fin (n+2) → Int := Fin.cases t (Fin.cases t types)
  have rel : Definable E inner (fun args => R (args (0 : Fin (n+1)).succ) (args 0)) := by
    have h := (relation.translate t).rename inner
      (Fin.cases (0 : Fin (n+1)).succ (fun _ => 0)) (by
        intro j
        cases j using Fin.cases with
        | zero => change t = 0 + t; omega
        | succ j => change t = 0 + t; omega)
    exact h.congr (fun _ => Iff.rfl)
  have first : Definable E inner (fun args => E (args (0 : Fin (n+1)).succ) (args i.succ.succ)) :=
    mem (0 : Fin (n+1)).succ i.succ.succ (by change (types i - 1) + 1 = types i; omega)
  have second : Definable E inner (fun args => E (args 0) (args i.succ.succ)) :=
    mem 0 i.succ.succ (by change (types i - 1) + 1 = types i; omega)
  exact (all t (all t (first.imp (rel.imp second)))).congr (fun _ => Iff.rfl)

end Definable

/-- The intersection of all internal closed supersets is a stratified
predicate whenever the generating edge is homogeneous. -/
theorem Definable.generatedMembers [Nonempty V]
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (seed : V) : Definable E (fun _ : Fin 1 => 0) (fun args =>
      ∀a, Subset E seed a → RelationClosed E R a → E (args 0) a) := by
  let types : Fin 2 → Int := Fin.cases 1 (fun _ => 0)
  have contains : Definable E types (fun args => Subset E seed (args 0)) :=
    Definable.subset_parameter seed 0
  have closed : Definable E types (fun args => RelationClosed E R (args 0)) :=
    relation.relationClosed 0
  have member : Definable E types (fun args => E (args 1) (args 0)) :=
    Definable.mem 1 0 rfl
  have predicate := (Definable.all 1 ((contains.and closed).imp member)).congr
    (fun args => show (∀ a, (Subset E seed a ∧ RelationClosed E R a) → E (args 0) a) ↔
      (∀ a, Subset E seed a → RelationClosed E R a → E (args 0) a) from by
        constructor
        · intro h a hs hc; exact h a ⟨hs, hc⟩
        · intro h a both; exact h a both.1 both.2)
  exact predicate

end OpenTuring.Theory.NF
