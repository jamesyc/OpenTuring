module
public import OpenTuring.Theory.NF.Closure
public import OpenTuring.Theory.NF.FiniteOperations
public import OpenTuring.SetTheory.FiniteCardinal

/-! Natural classes and finite-set induction constructed in pure NF.
This initial layer does not assume Infinity, Counting, Choice, or CS. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.FiniteCardinal

variable {V : Type u} {E : V → V → Prop}

namespace Definable

theorem successorMember {n : Nat} {types : Fin n → Int} [Nonempty V]
    (number member : Fin n) (next : types number = types member + 1) :
    Definable E types (fun args => SuccessorMember E (args number) (args member)) := by
  let t := types member
  let inner : Fin (n+2) → Int := Fin.cases (t - 1) (Fin.cases t types)
  have old : Definable E inner
      (fun args => E (args (0 : Fin (n+1)).succ) (args number.succ.succ)) :=
    mem (0 : Fin (n+1)).succ number.succ.succ (by change types member + 1 = types number; omega)
  have fresh : Definable E inner
      (fun args => ¬E (args 0) (args (0 : Fin (n+1)).succ)) :=
    (mem 0 (0 : Fin (n+1)).succ (by change t - 1 + 1 = t; omega)).not
  have extension : Definable E inner (fun args =>
      Adjoin E (args (0 : Fin (n+1)).succ) (args 0) (args member.succ.succ)) :=
    adjoin (0 : Fin (n+1)).succ 0 member.succ.succ
      (by change t = t - 1 + 1; omega) rfl
  exact (ex t (ex (t - 1) (old.and (fresh.and extension)))).congr (fun args => by
    constructor
    · rintro ⟨b, x, member, fresh, extension⟩
      exact ⟨b, member, x, fresh, extension⟩
    · rintro ⟨b, member, x, fresh, extension⟩
      exact ⟨b, x, member, fresh, extension⟩)

theorem successorMember_parameter {n : Nat} {types : Fin n → Int} [Nonempty V]
    (number : V) (member : Fin n) :
    Definable E types (fun args => SuccessorMember E number (args member)) := by
  have h : Definable E (Fin.cases (types member + 1) types)
      (fun args => SuccessorMember E (args 0) (args member.succ)) :=
    successorMember 0 member.succ rfl
  exact (h.instantiate (types member + 1) number).congr (fun _ => Iff.rfl)

theorem classSuccessor {n : Nat} {types : Fin n → Int} [Nonempty V]
    (number result : Fin n) (same : types number = types result) :
    Definable E types (fun args => Successor E (args number) (args result)) := by
  have member : Definable E (Fin.cases (types number - 1) types)
      (fun args => E (args 0) (args result.succ)) :=
    mem 0 result.succ (by simp [same])
  have spec : Definable E (Fin.cases (types number - 1) types)
      (fun args => SuccessorMember E (args number.succ) (args 0)) :=
    successorMember number.succ 0 (by simp)
  exact (all (types number - 1) (member.iff spec)).congr (fun _ => Iff.rfl)

/-- Internal finiteness is stratified with any fixed natural-class domain. -/
theorem finite {n : Nat} {types : Fin n → Int} [Nonempty V]
    (domain : V) (a : Fin n) :
    Definable E types (fun args => Finite E domain (args a)) := by
  have natural : Definable E (Fin.cases (types a + 1) types)
      (fun args => E (args 0) domain) := mem_parameter 0 domain
  have member : Definable E (Fin.cases (types a + 1) types)
      (fun args => E (args a.succ) (args 0)) := mem a.succ 0 rfl
  exact (ex (types a + 1) (natural.and member)).congr (fun _ => Iff.rfl)

end Definable

namespace SetModel
variable (model : SetModel E)
include model

theorem finiteSuccessor_exists (n : V) : ∃ next, Successor E n next := by
  letI := model.nonempty
  have h : Definable E (fun _ : Fin 1 => 0)
      (fun args => SuccessorMember E n (args 0)) :=
    Definable.successorMember_parameter n 0
  exact h.set_exists model

/-- The natural-class domain is constructed for the specified zero object. -/
theorem naturalClasses_exists (zero : V) :
    ∃ domain, NaturalClasses E zero domain := by
  letI := model.nonempty
  have relation : Definable E (fun _ : Fin 2 => 0)
      (fun args => Successor E (args 0) (args 1)) :=
    Definable.classSuccessor 0 1 rfl
  obtain ⟨seed, seedSpec⟩ := model.pair_exists zero zero
  obtain ⟨domain, generated⟩ := model.generated_exists relation seed
  have zero_mem : E zero domain := generated.includes zero ((seedSpec zero).mpr (.inl rfl))
  refine ⟨domain, zero_mem, generated.closed, ?_⟩
  intro a base step
  apply generated.induction model.intersection_exists
  · intro x hx
    rcases (seedSpec x).mp hx with rfl | rfl <;> exact base
  · exact step

/-- Zero is the class containing precisely the empty set. -/
theorem finiteCardinal_exists : ∃ empty zero domain,
    Empty E empty ∧ Pair E empty empty zero ∧ NaturalClasses E zero domain := by
  obtain ⟨empty, emptySpec⟩ := model.empty_exists
  obtain ⟨zero, zeroSpec⟩ := model.pair_exists empty empty
  obtain ⟨domain, natural⟩ := model.naturalClasses_exists zero
  exact ⟨empty, zero, domain, emptySpec, zeroSpec, natural⟩

/-- The set-induction interface applies to every stratified definable predicate. -/
theorem natural_induction {zero domain : V} (natural : NaturalClasses E zero domain)
    {P : V → Prop} {t : Int}
    (defined : Definable E (fun _ : Fin 1 => t) (fun args => P (args 0)))
    (base : P zero)
    (step : ∀ n next, E n domain → P n → Successor E n next → P next) :
    ∀ n, E n domain → P n := by
  obtain ⟨family, spec⟩ := defined.set_exists model
  have all := natural.induction family ((spec zero).mpr base)
    (fun n next hn hp successor => (spec next).mpr (step n next hn ((spec n).mp hp) successor))
  exact fun n hn => (spec n).mp (all n hn)

/-- Set induction for internally finite sets, before any Infinity assumption. -/
theorem finiteSet_induction {empty zero domain family : V}
    (zeroSpec : Pair E empty empty zero) (natural : NaturalClasses E zero domain)
    (base : E empty family)
    (step : ∀ a x result, E a family → Adjoin E a x result → E result family) :
    ∀ a, Finite E domain a → E a family := by
  letI := model.nonempty
  have member : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
      (fun args => E (args 0) (args 1)) := Definable.mem 0 1 rfl
  have familyMember : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
      (fun args => E (args 0) family) := Definable.mem_parameter 0 family
  have predicate : Definable E (fun _ : Fin 1 => 1)
      (fun args => ∀ a, E a (args 0) → E a family) :=
    (Definable.all 0 (member.imp familyMember)).congr (fun _ => Iff.rfl)
  obtain ⟨classes, spec⟩ := predicate.set_exists model (P := fun n => ∀ a, E a n → E a family)
  have zero_mem : E zero classes := by
    apply (spec zero).mpr
    intro a ha
    rcases (zeroSpec a).mp ha with rfl | rfl <;> exact base
  have closed : ∀ n next, E n domain → E n classes → Successor E n next → E next classes := by
    intro n next _ hn successor
    apply (spec next).mpr
    intro a ha
    obtain ⟨b, hb, x, _, extension⟩ := (successor a).mp ha
    exact step b x a ((spec n).mp hn b hb) extension
  intro a finite
  obtain ⟨n, hn, ha⟩ := finite
  exact (spec n).mp (natural.induction classes zero_mem closed n hn) a ha

theorem finiteSet_induction_definable {empty zero domain : V}
    (zeroSpec : Pair E empty empty zero) (natural : NaturalClasses E zero domain)
    {P : V → Prop} {t : Int}
    (defined : Definable E (fun _ : Fin 1 => t) (fun args => P (args 0)))
    (base : P empty)
    (step : ∀ a x result, P a → Adjoin E a x result → P result) :
    ∀ a, Finite E domain a → P a := by
  obtain ⟨family, spec⟩ := defined.set_exists model
  have all := model.finiteSet_induction zeroSpec natural ((spec empty).mpr base)
    (fun a x result ha extension => (spec result).mpr (step a x result ((spec a).mp ha) extension))
  exact fun a ha => (spec a).mp (all a ha)

/-- Adjoining an element preserves internal finiteness. -/
theorem finite_adjoin {zero domain a x result : V}
    (natural : NaturalClasses E zero domain) (finite : Finite E domain a)
    (extension : Adjoin E a x result) : Finite E domain result := by
  classical
  by_cases member : E x a
  · exact (extension.eq_of_mem model.extensional member).symm ▸ finite
  · obtain ⟨n, hn, ha⟩ := finite
    obtain ⟨next, successor⟩ := model.finiteSuccessor_exists n
    exact ⟨next, natural.successor_mem n next hn successor,
      (successor result).mpr ⟨a, ha, x, member, extension⟩⟩

end SetModel
end OpenTuring.Theory.NF
