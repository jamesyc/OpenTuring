module
public import OpenTuring.Logic.StratifiedDefinitions
public import OpenTuring.SetTheory.Membership.RelationImage

/-! Stratified relation-image predicate for a homogeneous relation.
This formula layer uses neither NF comprehension nor extensionality. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E R : V → V → Prop}

namespace Definable

theorem relationImage {n : Nat} {types : Fin n → Int} [Nonempty V]
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (source image : Fin n) (same : types source = types image) :
    Definable E types (fun args => RelationImage E R (args source) (args image)) := by
  let t := types source - 1
  let inner : Fin (n+2) → Int := Fin.cases t (Fin.cases t types)
  have rel : Definable E inner (fun args => R (args 0) (args (0 : Fin (n+1)).succ)) := by
    have h := (relation.translate t).rename inner
      (Fin.cases (0 : Fin (n+2)) (fun _ => (0 : Fin (n+1)).succ)) (by
        intro i
        cases i using Fin.cases with
        | zero => change t = 0 + t; omega
        | succ i => change t = 0 + t; omega)
    exact h.congr (fun _ => Iff.rfl)
  have member : Definable E inner (fun args => E (args 0) (args source.succ.succ)) :=
    mem 0 source.succ.succ (by change types source - 1 + 1 = types source; omega)
  have right := (member.and rel).ex_first
  have left : Definable E (Fin.cases t types) (fun args => E (args 0) (args image.succ)) :=
    mem 0 image.succ (by change types source - 1 + 1 = types image; omega)
  exact (left.iff right).all_first

end Definable

end OpenTuring.Theory.NF
