module
public import OpenTuring.Theory.NF.CardinalTaggedRelation
public import OpenTuring.Theory.NF.FiniteCardinal.Comparison
public import OpenTuring.Theory.NF.FiniteCardinal.Subset

/-! The final finite-cardinal contradiction for pure NF. All uses of descent
induction are accompanied by actual stratified definability witnesses. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.FiniteCardinal
open OpenTuring.SetTheory.Cardinal.TaggedDescent

variable {V : Type u} {E : V → V → Prop}

namespace Infinity

private theorem all_tags_definable {P : V → Tag → Prop}
    (defined : ∀ tag, Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0) tag)) :
    Definable E (fun _ : Fin 1 => 0) (fun args => ∀ tag, P (args 0) tag) := by
  apply ((defined .zero).and ((defined .one).and (defined .two))).congr
  intro args
  constructor
  · intro h tag
    cases tag with
    | zero => exact h.1
    | one => exact h.2.1
    | two => exact h.2.2
  · intro h
    exact ⟨h .zero, h .one, h .two⟩

private theorem exists_tags_definable {P : V → Tag → Prop}
    (defined : ∀ tag, Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0) tag)) :
    Definable E (fun _ : Fin 1 => 0) (fun args => ∃ tag, P (args 0) tag) := by
  apply ((defined .zero).or ((defined .one).or (defined .two))).congr
  intro args
  constructor
  · intro h
    exact h.elim (fun h => ⟨.zero, h⟩) (fun h => h.elim (fun h => ⟨.one, h⟩) (fun h => ⟨.two, h⟩))
  · rintro ⟨tag, h⟩
    cases tag with
    | zero => exact .inl h
    | one => exact .inr (.inl h)
    | two => exact .inr (.inr h)

theorem unique_defined [Nonempty V] {o : Operations V}
    (r : Relation o (TaggedClosure.Admissible (E := E)))
    (defined : ∀ tag, Definable E (fun _ : Fin 1 => 0) (fun args => r.holds (args 0) tag)) :
    TaggedClosure.Admissible (E := E) r.UniqueProperty := by
  intro tag
  apply all_tags_definable (P := fun a other => r.holds a other → other = tag)
  intro other
  have equal : Definable E (fun _ : Fin 1 => 0) (fun _ => other = tag) := by
    by_cases same : other = tag
    · exact (Definable.eq (E := E) (types := fun _ : Fin 1 => 0) 0 0 rfl).congr
        (fun _ => ⟨fun _ => same, fun _ => rfl⟩)
    · exact (Definable.falsity (E := E) (types := fun _ : Fin 1 => 0)).congr
        (fun _ => ⟨False.elim, fun h => same h⟩)
  exact (defined other).imp equal

private theorem raised_predicate {sigma : V → V} {P : V → Prop}
    (sigmaDefined : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
      (fun args => sigma (args 0) = args 1))
    (defined : Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0))) :
    Definable E (fun _ : Fin 1 => 0) (fun args => P (sigma (args 0))) := by
  let types : Fin 2 → Int := Fin.cases 1 (fun _ => 0)
  have sigma : Definable E types (fun args => sigma (args 1) = args 0) := by
    have h := sigmaDefined.rename types (Fin.cases (1 : Fin 2) (fun _ => 0)) (by decide)
    exact h.congr (fun _ => Iff.rfl)
  have high : Definable E types (fun args => P (args 0)) := by
    have h := (defined.translate 1).rename types (fun _ => 0) (by decide)
    exact h.congr (fun _ => Iff.rfl)
  apply (sigma.and high).ex_first.congr
  intro args
  change (∃ y, _ = y ∧ P y) ↔ _
  exact ⟨fun ⟨y, same, property⟩ => same.symm ▸ property, fun property => ⟨_, rfl, property⟩⟩

theorem shift_defined {o : Operations V}
    (r : Relation o (TaggedClosure.Admissible (E := E)))
    (singletonDefined : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
      (fun args => o.singleton (args 0) = args 1))
    (defined : ∀ tag, Definable E (fun _ : Fin 1 => 0) (fun args => r.holds (args 0) tag)) :
    TaggedClosure.Admissible (E := E) r.ShiftProperty := by
  intro tag
  exact (raised_predicate (P := fun a => r.holds a tag.next) singletonDefined (defined tag.next)).or
    (raised_predicate (P := fun a => r.holds a tag.next.next) singletonDefined (defined tag.next.next))

theorem untagged_defined {o : Operations V}
    (r : Relation o (TaggedClosure.Admissible (E := E)))
    (defined : ∀ tag, Definable E (fun _ : Fin 1 => 0) (fun args => r.holds (args 0) tag)) :
    Definable E (fun _ : Fin 1 => 0) (fun args => r.Untagged (args 0)) :=
  (exists_tags_definable defined).not

end Infinity

theorem SetModel.universal_not_finite_of_descent (model : SetModel E)
    {empty zero domain universalSet : V}
    (emptySpec : Empty E empty) (zeroSpec : Pair E empty empty zero)
    (natural : NaturalClasses E zero domain) (universal : ∀ x, E x universalSet)
    (relation : Relation (model.cardinalDescentOperations universalSet universal)
      (TaggedClosure.Admissible (E := E)))
    (defined : ∀ tag, Definable E (fun _ : Fin 1 => 0) (fun args => relation.holds (args 0) tag)) :
    ¬Finite E domain universalSet := by
  classical
  letI := model.nonempty
  intro finite
  have allFinite := model.finite_all_of_universal emptySpec zeroSpec natural universal finite
  have comparison : ∀ a, ¬Injects E a (model.singletons universalSet) →
      Injects E (model.singletons universalSet) a := by
    intro a outside
    exact (model.finite_comparable emptySpec zeroSpec natural (allFinite a) (model.singletons universalSet)).elim
      (fun h => (outside h).elim) id
  have fixed : Equinumerous E empty (model.singletons empty) := by
    rw [model.singletons_empty emptySpec]
    exact model.homogeneousGraphs.equinumerous_refl empty
  apply relation.contradiction (Infinity.unique_defined relation defined)
    (Infinity.shift_defined relation model.singletons_definable defined) comparison empty fixed
  intro emptyUntagged
  obtain ⟨family, familySpec⟩ := (Infinity.untagged_defined relation defined).set_exists model
  obtain ⟨largest, member, maximum⟩ := model.finite_nonempty_maximum emptySpec zeroSpec natural
    (allFinite family) (fun a _ => allFinite a) ⟨empty, (familySpec empty).mpr emptyUntagged⟩
  exact ⟨largest, (familySpec largest).mp member,
    fun a untagged => maximum a ((familySpec a).mpr untagged)⟩

/-- The universal set of every pure NF model is internally infinite. The
tagged relation and every induction predicate are constructed from stratified
comprehension, so no Infinity or Cantorian-set premise is required. -/
theorem SetModel.universal_not_finite (model : SetModel E)
    {empty zero domain universalSet : V}
    (emptySpec : Empty E empty) (zeroSpec : Pair E empty empty zero)
    (natural : NaturalClasses E zero domain) (universal : ∀ x, E x universalSet) :
    ¬Finite E domain universalSet :=
  model.universal_not_finite_of_descent emptySpec zeroSpec natural universal
    (model.cardinalTaggedRelation universalSet universal)
    (model.cardinalTaggedRelation_defined universalSet universal)

end OpenTuring.Theory.NF
