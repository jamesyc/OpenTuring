module
public import OpenTuring.Theory.NFU.Definability
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Graphs
public import OpenTuring.SetTheory.Membership.Context

/-! Internal pairs in NFU, reusing the neutral membership graph definitions.
Uniqueness invokes extensionality only after proving that the objects in
question are sets. Singleton and Kuratowski pair graphs have their actual
relative type increments; they are not treated as homogeneous operations.
-/
@[expose] public section

namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal
open NF (Definable)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop}
variable (model : SetModel S E)
include model

theorem pair_set {a b p : V} (spec : Pair E a b p) : S p :=
  model.member_set ((spec a).mpr (.inl rfl))

theorem pair_unique {a b p q : V} (first : Pair E a b p) (second : Pair E a b q) : p = q :=
  model.extensional (model.pair_set first) (model.pair_set second)
    (fun x => (first x).trans (second x).symm)

theorem orderedPair_set {a b p : V} (spec : OrderedPair E a b p) : S p := by
  obtain ⟨aa,ab,_,_,pair⟩ := spec
  exact model.pair_set pair

theorem orderedPair_unique {a b p q : V}
    (first : OrderedPair E a b p) (second : OrderedPair E a b q) : p = q := by
  obtain ⟨aa,ab,haa,hab,hp⟩ := first
  obtain ⟨aa',ab',haa',hab',hq⟩ := second
  cases model.pair_unique haa haa'
  cases model.pair_unique hab hab'
  exact model.pair_unique hp hq

section Inhabited
variable [Nonempty V]

theorem empty_exists : ∃a, S a ∧ ∀x, ¬E x a := by
  obtain ⟨a,setA,spec⟩ := model.set_exists (P := fun _ => False) (t := 0)
    (Definable.falsity (E := E) (types := fun _ : Fin 1 => 0))
  exact ⟨a,setA,fun x member => (spec x).mp member⟩

noncomputable def empty : V := model.empty_exists.choose

theorem empty_set : S model.empty := model.empty_exists.choose_spec.1

theorem empty_spec (x : V) : ¬E x model.empty := model.empty_exists.choose_spec.2 x

/-- The set predicate is definable in the ordinary membership fragment using
the canonical empty set as a parameter. Memberless urelements remain distinct. -/
theorem set_iff_empty_or_member (a : V) : S a ↔ a = model.empty ∨ ∃x, E x a := by
  classical
  constructor
  · intro setA
    by_cases member : ∃x, E x a
    · exact .inr member
    · left
      apply model.extensional setA model.empty_set
      intro x
      exact ⟨fun h => False.elim (member ⟨x,h⟩),
        fun h => False.elim (model.empty_spec x h)⟩
  · rintro (same | ⟨x,member⟩)
    · exact same.symm ▸ model.empty_set
    · exact model.member_set member

theorem set_defined {n : Nat} (types : Fin n → Int) (a : Fin n) :
    Definable E types (fun args => S (args a)) := by
  have member : Definable E (Fin.cases (types a - 1) types)
      (fun args => E (args 0) (args a.succ)) := Definable.mem 0 a.succ (by simp)
  have some : Definable E types (fun args => ∃x, E x (args a)) := member.ex_first
  exact ((Definable.eq_parameter a model.empty).or some).congr
    (fun args => (model.set_iff_empty_or_member (args a)).symm)

end Inhabited

theorem pairing : Pairing E := by
  intro a b
  have defined : Definable E (fun _ : Fin 1 => 0)
      (fun args => args 0 = a ∨ args 0 = b) :=
    (Definable.eq_parameter 0 a).or (Definable.eq_parameter 0 b)
  obtain ⟨p,_,spec⟩ := model.set_exists (P := fun x => x = a ∨ x = b) (t := 0) defined
  exact ⟨p,spec⟩

noncomputable def singleton (a : V) : V := model.pairing.pair a a

theorem singleton_spec (a : V) : Pair E a a (model.singleton a) :=
  model.pairing.mem_pair a a

theorem singleton_set (a : V) : S (model.singleton a) :=
  model.pair_set (model.singleton_spec a)

theorem mem_singleton (x a : V) : E x (model.singleton a) ↔ x = a := by
  exact (model.singleton_spec a x).trans ⟨fun h => h.elim id id,fun h => .inl h⟩

theorem singleton_injective {a b : V} (same : model.singleton a = model.singleton b) : a = b := by
  have member := (model.mem_singleton a a).mpr rfl
  rw [same] at member
  exact (model.mem_singleton a b).mp member

noncomputable def orderedPair (a b : V) : V :=
  model.pairing.pair (model.singleton a) (model.pairing.pair a b)

theorem orderedPair_spec (a b : V) : OrderedPair E a b (model.orderedPair a b) :=
  ⟨model.singleton a,model.pairing.pair a b,model.singleton_spec a,
    model.pairing.mem_pair a b,model.pairing.mem_pair _ _⟩

theorem orderedPair_injective {a b c d : V}
    (same : model.orderedPair a b = model.orderedPair c d) : a = c ∧ b = d := by
  have first := model.orderedPair_spec a b
  rw [same] at first
  exact OpenTuring.Logic.FirstOrder.Internal.orderedPair_injective first (model.orderedPair_spec c d)

variable [Nonempty V]

/-- The selected singleton object has the same typed definition as its neutral
membership specification. -/
theorem singleton_defined {n : Nat} {types : Fin n → Int} (x p : Fin n)
    (next : types p = types x + 1) :
    Definable E types (fun args => model.singleton (args x) = args p) :=
  (Definable.pair x x p rfl next).congr (fun args =>
    ⟨fun spec => model.pair_unique (model.singleton_spec (args x)) spec,
      fun same => same ▸ model.singleton_spec (args x)⟩)

theorem orderedPair_defined {n : Nat} {types : Fin n → Int} (x y p : Fin n)
    (same : types x = types y) (next : types p = types x + 2) :
    Definable E types (fun args => model.orderedPair (args x) (args y) = args p) :=
  (Definable.orderedPair x y p same next).congr (fun args =>
    ⟨fun spec => model.orderedPair_unique (model.orderedPair_spec (args x) (args y)) spec,
      fun same => same ▸ model.orderedPair_spec (args x) (args y)⟩)

end SetModel
end OpenTuring.Theory.NFU
