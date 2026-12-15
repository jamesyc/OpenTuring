module
public import OpenTuring.Theory.NF.FiniteCardinal.Subset

/-! Removing an element from a successor class, and disjointness of the
natural classes. These facts precede any Infinity assumption. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.FiniteCardinal

variable {V : Type u} {E : V → V → Prop}

private def RemovalProperty (E : V → V → Prop) (n : V) : Prop :=
  ∀ next a x removed, Successor E n next → E a next → E x a → Remove E a x removed → E removed n

private theorem removalProperty_definable [Nonempty V] :
    Definable E (fun _ : Fin 1 => 2) (fun args => RemovalProperty E (args 0)) := by
  let types : Fin 5 → Int := Fin.cases 1 (Fin.cases 0 (Fin.cases 1 (fun _ => 2)))
  have successor : Definable E types
      (fun args => Successor E (args 4) (args 3)) := Definable.classSuccessor 4 3 rfl
  have member : Definable E types (fun args => E (args 2) (args 3)) := Definable.mem 2 3 rfl
  have point : Definable E types (fun args => E (args 1) (args 2)) := Definable.mem 1 2 rfl
  have removal : Definable E types
      (fun args => Remove E (args 2) (args 1) (args 0)) := Definable.remove 2 1 0 rfl rfl
  have result : Definable E types (fun args => E (args 0) (args 4)) := Definable.mem 0 4 rfl
  exact (successor.imp (member.imp (point.imp (removal.imp result)))).all_first.all_first.all_first.all_first

namespace SetModel
variable (model : SetModel E)
include model

theorem natural_remove {empty zero domain n next a x removed : V}
    (emptySpec : Empty E empty) (zeroSpec : Pair E empty empty zero)
    (natural : NaturalClasses E zero domain) (member : E n domain)
    (successor : Successor E n next) (ha : E a next) (hx : E x a)
    (removal : Remove E a x removed) : E removed n := by
  classical
  letI := model.nonempty
  have base : RemovalProperty E zero := by
    intro next a x removed successor member hx removal
    obtain ⟨old, oldMember, point, _, extension⟩ := (successor a).mp member
    have same : old = empty := ((zeroSpec old).mp oldMember).elim id id
    subst old
    have pointEq : x = point := ((extension x).mp hx).elim
      (fun h => (emptySpec x h).elim) id
    subst point
    have removedEq := extension.remove_new model.extensional (emptySpec x) removal
    exact removedEq.symm ▸ (zeroSpec empty).mpr (.inl rfl)
  have step : ∀ n next, E n domain → RemovalProperty E n →
      Successor E n next → RemovalProperty E next := by
    intro n next _ ih successor after a x removed afterSpec member hx removal
    obtain ⟨old, oldMember, point, fresh, extension⟩ := (afterSpec a).mp member
    by_cases same : x = point
    · subst point
      exact (extension.remove_new model.extensional fresh removal).symm ▸ oldMember
    · have oldPoint : E x old := ((extension x).mp hx).elim id (fun h => (same h).elim)
      obtain ⟨part, partSpec⟩ := model.remove_exists old x
      have partMember : E part n := ih next old x part successor oldMember oldPoint partSpec
      have freshPart : ¬E point part := fun h => fresh ((partSpec point).mp h).1
      have restored : Adjoin E part point removed := extension.remove_other same removal partSpec
      exact (successor removed).mpr ⟨part, partMember, point, freshPart, restored⟩
  exact model.natural_induction natural removalProperty_definable base step n member
    next a x removed successor ha hx removal

private def DisjointProperty (domain n : V) : Prop :=
  ∀ m a, E m domain → E a n → E a m → n = m

omit model in
private theorem disjointProperty_definable [Nonempty V] (domain : V) :
    Definable E (fun _ : Fin 1 => 2) (fun args => DisjointProperty (E := E) domain (args 0)) := by
  let types : Fin 3 → Int := Fin.cases 1 (fun _ => 2)
  have natural : Definable E types (fun args => E (args 1) domain) := Definable.mem_parameter 1 domain
  have left : Definable E types (fun args => E (args 0) (args 2)) := Definable.mem 0 2 rfl
  have right : Definable E types (fun args => E (args 0) (args 1)) := Definable.mem 0 1 rfl
  have equal : Definable E types (fun args => args 2 = args 1) := Definable.eq 2 1 rfl
  exact (natural.imp (left.imp (right.imp equal))).all_first.all_first

theorem natural_disjoint {empty zero domain n m a : V}
    (emptySpec : Empty E empty) (zeroSpec : Pair E empty empty zero)
    (natural : NaturalClasses E zero domain) (hn : E n domain) (hm : E m domain)
    (ha : E a n) (hb : E a m) : n = m := by
  letI := model.nonempty
  have base : DisjointProperty (E := E) domain zero := by
    intro m a hm ha hb
    have same : a = empty := ((zeroSpec a).mp ha).elim id id
    subst a
    rcases model.natural_predecessor natural hm with rfl | ⟨k, _, successor⟩
    · rfl
    · exact (successor.empty_not_mem emptySpec hb).elim
  have step : ∀ n next, E n domain → DisjointProperty (E := E) domain n →
      Successor E n next → DisjointProperty (E := E) domain next := by
    intro n next _ ih successor m a hm ha hb
    rcases model.natural_predecessor natural hm with rfl | ⟨k, hk, other⟩
    · have same : a = empty := ((zeroSpec a).mp hb).elim id id
      subst a
      exact (successor.empty_not_mem emptySpec ha).elim
    · obtain ⟨old, oldMember, x, fresh, extension⟩ := (successor a).mp ha
      obtain ⟨removed, removeSpec⟩ := model.remove_exists a x
      have oldEq : removed = old := extension.remove_new model.extensional fresh removeSpec
      have removedMember : E removed k := model.natural_remove emptySpec zeroSpec natural hk other hb
        ((extension x).mpr (.inr rfl)) removeSpec
      have oldOther : E old k := oldEq ▸ removedMember
      have same : n = k := ih k old hk oldMember oldOther
      subst k
      exact successor.unique model.extensional other
  exact model.natural_induction natural (disjointProperty_definable domain) base step n hn m a hm ha hb

end SetModel
end OpenTuring.Theory.NF
