module
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Graphs
public import OpenTuring.SetTheory.Membership.RelationGraph

/-! The exact stratified membership formula for a homogeneous relation's
Kuratowski graph, independently of the chosen comprehension theory. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
variable {V : Type u} {E R : V → V → Prop}

theorem Definable.relationGraphMember [Nonempty V]
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    Definable E (fun _ : Fin 1 => 2)
      (fun args => ∃ x y, R x y ∧ OrderedPair E x y (args 0)) := by
  let types : Fin 3 → Int := Fin.cases 0 (Fin.cases 0 (fun _ => 2))
  have rel : Definable E types (fun args => R (args 1) (args 0)) := by
    have h := relation.rename types (Fin.cases (1 : Fin 3) (fun _ => 0)) (by decide)
    exact h.congr (fun _ => Iff.rfl)
  have pair : Definable E types (fun args => OrderedPair E (args 1) (args 0) (args 2)) :=
    Definable.orderedPair 1 0 2 rfl rfl
  exact (rel.and pair).ex_first.ex_first

end OpenTuring.Theory.NF
