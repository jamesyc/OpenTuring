module
public import OpenTuring.Theory.NF.FiniteCardinal.Removal
public import OpenTuring.Theory.NF.RelationGraph

/-! Consequences of an explicit Infinity premise for the finite-cardinal
construction. Keeping this intermediate layer separate allows clients to
use it independently of the later proof in `NF.Infinity`. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.FiniteCardinal

variable {V : Type u} {E : V → V → Prop}

namespace SetModel
variable (model : SetModel E)
include model

theorem finite_omits {domain universalSet a : V} (universal : ∀ x, E x universalSet)
    (infinite : ¬Finite E domain universalSet) (finite : Finite E domain a) :
    ∃ x, ¬E x a := by
  classical
  apply Classical.byContradiction
  intro noMissing
  have all : ∀ x, E x a := fun x => Classical.byContradiction (fun hx => noMissing ⟨x, hx⟩)
  have same : a = universalSet := model.extensional a universalSet (fun x => ⟨fun _ => universal x, fun _ => all x⟩)
  exact infinite (same ▸ finite)

theorem natural_inhabited_of_infinity {empty zero domain universalSet : V}
    (zeroSpec : Pair E empty empty zero) (natural : NaturalClasses E zero domain)
    (universal : ∀ x, E x universalSet) (infinite : ¬Finite E domain universalSet) :
    ∀ n, E n domain → ∃ a, E a n := by
  letI := model.nonempty
  have member : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
      (fun args => E (args 0) (args 1)) := Definable.mem 0 1 rfl
  have predicate : Definable E (fun _ : Fin 1 => 1)
      (fun args => ∃ a, E a (args 0)) := member.ex_first
  apply model.natural_induction natural (P := fun n => ∃ a, E a n) predicate
  · exact ⟨empty, (zeroSpec empty).mpr (.inl rfl)⟩
  · intro n next hn inhabited successor
    obtain ⟨a, ha⟩ := inhabited
    obtain ⟨x, fresh⟩ := model.finite_omits universal infinite ⟨n, hn, ha⟩
    obtain ⟨result, extension⟩ := model.adjoin_exists a x
    exact ⟨result, (successor result).mpr ⟨a, ha, x, fresh, extension⟩⟩

theorem successor_injective_of_infinity {empty zero domain universalSet n m next : V}
    (emptySpec : Empty E empty) (zeroSpec : Pair E empty empty zero)
    (natural : NaturalClasses E zero domain) (universal : ∀ x, E x universalSet)
    (infinite : ¬Finite E domain universalSet) (hn : E n domain) (hm : E m domain)
    (first : Successor E n next) (second : Successor E m next) : n = m := by
  obtain ⟨a, ha⟩ := model.natural_inhabited_of_infinity zeroSpec natural universal infinite n hn
  obtain ⟨x, fresh⟩ := model.finite_omits universal infinite ⟨n, hn, ha⟩
  obtain ⟨result, extension⟩ := model.adjoin_exists a x
  have member : E result next := (first result).mpr ⟨a, ha, x, fresh, extension⟩
  obtain ⟨removed, removal⟩ := model.remove_exists result x
  have oldEq : removed = a := Adjoin.remove_new model.extensional extension fresh removal
  have oldMember : E removed m := model.natural_remove emptySpec zeroSpec natural hm second member
    ((extension x).mpr (.inr rfl)) removal
  exact model.natural_disjoint emptySpec zeroSpec natural hn hm ha (oldEq ▸ oldMember)

/-- A represented universal injection omitting zero, conditional precisely on
the displayed Infinity assertion. The graph uses successor on the natural
classes and the identity elsewhere. -/
theorem universe_shift_of_infinity {empty zero domain universalSet : V}
    (emptySpec : Empty E empty) (zeroSpec : Pair E empty empty zero)
    (natural : NaturalClasses E zero domain) (universal : ∀ x, E x universalSet)
    (infinite : ¬Finite E domain universalSet) :
    ∃ graph, Injection E universalSet universalSet graph ∧ ∀ x, ¬At E graph x zero := by
  classical
  letI := model.nonempty
  let R : V → V → Prop := fun x y =>
    (E x domain ∧ Successor E x y) ∨ (¬E x domain ∧ x = y)
  have member : Definable E (fun _ : Fin 2 => 0) (fun args => E (args 0) domain) :=
    Definable.mem_parameter 0 domain
  have successor : Definable E (fun _ : Fin 2 => 0)
      (fun args => Successor E (args 0) (args 1)) := Definable.classSuccessor 0 1 rfl
  have equal : Definable E (fun _ : Fin 2 => 0) (fun args => args 0 = args 1) :=
    Definable.eq 0 1 rfl
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) :=
    (member.and successor).or (member.not.and equal)
  obtain ⟨graph, spec⟩ := model.relationGraph_exists defined
  have total : ∀ x, E x universalSet → ∃ y, R x y := by
    intro x _
    by_cases hx : E x domain
    · obtain ⟨next, successor⟩ := model.finiteSuccessor_exists x
      exact ⟨next, .inl ⟨hx, successor⟩⟩
    · exact ⟨x, .inr ⟨hx, rfl⟩⟩
  have unique : ∀ x y z, R x y → R x z → y = z := by
    intro x y z first second
    rcases first with ⟨hx, sy⟩ | ⟨hx, rfl⟩
    · rcases second with ⟨_, sz⟩ | ⟨hx', _⟩
      · exact sy.unique model.extensional sz
      · exact (hx' hx).elim
    · rcases second with ⟨hx', _⟩ | ⟨_, same⟩
      · exact (hx hx').elim
      · exact same
  refine ⟨graph, ⟨spec.functionOn model.pair_exists total unique (fun x _ _ => universal x),
    fun _ y _ => universal y, ?_⟩, ?_⟩
  · intro x y z first second
    have left := (spec.value model.pair_exists).mp first
    have right := (spec.value model.pair_exists).mp second
    rcases left with ⟨hx, sx⟩ | ⟨hx, sameX⟩
    · rcases right with ⟨hy, sy⟩ | ⟨hy, sameY⟩
      · exact model.successor_injective_of_infinity emptySpec zeroSpec natural universal infinite hx hy sx sy
      · exact (hy (sameY.symm ▸ natural.successor_mem x z hx sx)).elim
    · rcases right with ⟨hy, sy⟩ | ⟨_, sameY⟩
      · exact (hx (sameX.symm ▸ natural.successor_mem y z hy sy)).elim
      · exact sameX.trans sameY.symm
  · intro x value
    rcases (spec.value model.pair_exists).mp value with ⟨_, successor⟩ | ⟨hx, same⟩
    · exact successor.ne_zero emptySpec zeroSpec rfl
    · exact hx (same.symm ▸ natural.zero_mem)

end SetModel
end OpenTuring.Theory.NF
