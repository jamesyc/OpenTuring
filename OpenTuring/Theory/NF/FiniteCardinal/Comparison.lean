module

public import OpenTuring.Theory.NF.FiniteCardinal
public import OpenTuring.Theory.NF.Injections

/-! Injection comparison for internally finite sets and maxima in finite
families. The proofs use the stratified finite-set induction established in
pure NF and require neither Infinity nor Cantorian sets. -/

@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.FiniteCardinal

variable {V : Type u} {E : V → V → Prop}

namespace SetModel
variable (model : SetModel E)
include model

/-- An internally finite set is comparable by internal injections with every
set, including sets not assumed internally finite. -/
theorem finite_comparable {empty zero domain a : V}
    (emptySpec : Empty E empty) (zeroSpec : Pair E empty empty zero)
    (natural : NaturalClasses E zero domain) (finite : Finite E domain a) :
    ∀ b, Injects E a b ∨ Injects E b a := by
  letI := model.nonempty
  let graphs := model.homogeneousGraphs
  have defined : Definable E (fun _ : Fin 1 => 0)
      (fun args => ∀ b, Injects E (args 0) b ∨ Injects E b (args 0)) :=
    ((Definable.injects (types := fun _ : Fin 2 => 0) 1 0 rfl).or
      (Definable.injects 0 1 rfl)).all_first
  have base : ∀ b, Injects E empty b ∨ Injects E b empty :=
    fun b => .inl (graphs.injects_empty emptySpec b)
  exact model.finiteSet_induction_definable zeroSpec natural defined base graphs.comparable_adjoin a finite

private def MaximumProperty (domain family : V) : Prop :=
  (∀ a, E a family → Finite E domain a) →
    (∃ a, E a family) → ∃ largest, E largest family ∧ ∀ a, E a family → Injects E a largest

omit model in
private theorem maximumProperty_definable [Nonempty V] (domain : V) :
    Definable E (fun _ : Fin 1 => 1) (fun args => MaximumProperty (E := E) domain (args 0)) := by
  let memberTypes : Fin 2 → Int := Fin.cases 0 (fun _ => 1)
  have member : Definable E memberTypes (fun args => E (args 0) (args 1)) := Definable.mem 0 1 rfl
  have finite : Definable E memberTypes (fun args => Finite E domain (args 0)) :=
    Definable.finite domain 0
  have allFinite := (member.imp finite).all_first
  have inhabited := member.ex_first
  let compareTypes : Fin 3 → Int := Fin.cases 0 memberTypes
  have oldMember : Definable E compareTypes (fun args => E (args 0) (args 2)) := Definable.mem 0 2 rfl
  have smaller : Definable E compareTypes (fun args => Injects E (args 0) (args 1)) :=
    Definable.injects 0 1 rfl
  have maximum := (member.and (oldMember.imp smaller).all_first).ex_first
  exact allFinite.imp (inhabited.imp maximum)

/-- Every nonempty internally finite family of internally finite sets contains
an element into which all its members inject. No choice function is assumed. -/
theorem finite_nonempty_maximum {empty zero domain family : V}
    (emptySpec : Empty E empty) (zeroSpec : Pair E empty empty zero)
    (natural : NaturalClasses E zero domain) (finite : Finite E domain family)
    (membersFinite : ∀ a, E a family → Finite E domain a) (inhabited : ∃ a, E a family) :
    ∃ largest, E largest family ∧ ∀ a, E a family → Injects E a largest := by
  classical
  letI := model.nonempty
  have base : MaximumProperty (E := E) domain empty := by
    rintro _ ⟨a, ha⟩
    exact (emptySpec a ha).elim
  have step : ∀ old x enlarged, MaximumProperty (E := E) domain old →
      Adjoin E old x enlarged → MaximumProperty (E := E) domain enlarged := by
    intro old x enlarged ih extension allFinite _
    have included : ∀ a, E a old → E a enlarged := fun a ha => (extension a).mpr (.inl ha)
    have xMember : E x enlarged := (extension x).mpr (.inr rfl)
    by_cases oldInhabited : ∃ a, E a old
    · obtain ⟨largest, hLargest, maximum⟩ := ih (fun a ha => allFinite a (included a ha)) oldInhabited
      rcases model.finite_comparable emptySpec zeroSpec natural (allFinite x xMember) largest with
        smaller | larger
      · refine ⟨largest, included largest hLargest, ?_⟩
        intro a ha
        rcases (extension a).mp ha with old | rfl
        · exact maximum a old
        · exact smaller
      · refine ⟨x, xMember, ?_⟩
        intro a ha
        rcases (extension a).mp ha with old | rfl
        · exact model.homogeneousGraphs.injects_trans (maximum a old) larger
        · exact model.homogeneousGraphs.injects_refl _
    · refine ⟨x, xMember, ?_⟩
      intro a ha
      rcases (extension a).mp ha with old | rfl
      · exact (oldInhabited ⟨a, old⟩).elim
      · exact model.homogeneousGraphs.injects_refl _
  have all := model.finiteSet_induction_definable zeroSpec natural
    (maximumProperty_definable domain) base step family finite
  exact all membersFinite inhabited

end SetModel
end OpenTuring.Theory.NF
