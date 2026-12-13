module
public import OpenTuring.Theory.I0.Iteration.Hulls.FixedHullElementarity
public import OpenTuring.SetTheory.Collapse.LocalCollapses

public section

open OpenTuring.SetTheory.Classes (class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.SetTheory.Collapse (MostowskiCollapse InternallyExtensional InternallyWellFounded LocalCollapseAt mostowski_collapse)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (a b : V) => a ∈ b)

private def membershipCollapseDef : SetTheorySemisentence 3 :=
  “A values g. !IsTransitive.dfn values ∧ !OpenTuring.SetTheory.Graphs.functionGraph g values A ∧ !range.dfn values g ∧
    ∀ a b x y, !atDef g a x → !atDef g b y → ((a = b ↔ x = y) ∧ (a ∈ b ↔ x ∈ y))”

private theorem membershipCollapse_defines : ℒₛₑₜ-relation₃[V] (fun A values g => MostowskiCollapse A E values g)
    via membershipCollapseDef :=
  .mk fun v => by
    simp [membershipCollapseDef, IsTransitive.defined.iff, OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,
      range.defined.iff, at_defines.iff, at_iff_mem_kpair, Matrix.comp_vecCons', Function.comp_def,
      Matrix.vec_single_eq_const]
    exact ⟨fun ⟨transitive, fn, onto, reflects⟩ => ⟨transitive, fn, onto.symm, reflects⟩,
      fun h => ⟨h.transitive, h.function, h.onto.symm, h.reflects⟩⟩

abbrev HullCoreAt (X history p x : V) : Prop := LocalCollapseAt (FixedHullMember X history) E p x

def hullCoreAtDef : SetTheorySemisentence 4 :=
  “X history p x. ∃ A values g, (∀ a ∈ A, !fixedHullMemberDef X history a) ∧
    (∀ a ∈ A, ∀ b, !fixedHullMemberDef X history b → b ∈ a → b ∈ A) ∧
    !membershipCollapseDef A values g ∧ !atDef g p x”

theorem hullCoreAt_defines : ℒₛₑₜ-relation₄[V] HullCoreAt via hullCoreAtDef :=
  .mk fun v => by simp [hullCoreAtDef, HullCoreAt, LocalCollapseAt,
    fixedHullMember_defines.iff, membershipCollapse_defines.iff, at_defines.iff, at_iff_mem_kpair,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

@[expose] def CollapsedHullCore (X history x : V) : Prop := ∃ p, HullCoreAt X history p x

instance (X history : V) : TransitiveClass (CollapsedHullCore X history) where
  mem := by
    intro x y inCore member
    obtain ⟨p, A, values, g, nodes, down, collapse, entry⟩ := inCore
    have inside := (mem_of_mem_functions collapse.function entry).2
    have yIn := collapse.transitive.transitive x inside y member
    obtain ⟨q, hit⟩ := mem_range_iff.mp (collapse.onto.symm ▸ yIn)
    exact ⟨q, A, values, g, nodes, down, collapse, hit⟩
  defined := by
    letI := (hullCoreAt_defines (V := V)).to_definable
    have read : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => HullCoreAt X history (v 0) (v 1)) :=
      DefinableRel₄.comp (P := HullCoreAt) (DefinableFunction.const X) (DefinableFunction.const history)
        (DefinableFunction.projection 0) (DefinableFunction.projection 1)
    exact Definable.exs (R := fun v p => HullCoreAt X history p (v 0)) read

section Hull

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))

include w closed clock pairs onto states

/-- The membership relation on the elementary hull class is extensional. -/
theorem Witness.hull_core_extensional {a b : V} (ha : FixedHullMember X history a) (hb : FixedHullMember X history b)
    (same : ∀ t, FixedHullMember X history t → (t ∈ a ↔ t ∈ b)) : a = b := by
  let Point := ConstructiblePoint X
  let test : Formula 3 := (.mem 0 1 : Formula 3).conjunction ((.mem 0 2 : Formula 3).negation)
  have subset {p q : V} (hp : FixedHullMember X history p) (hq : FixedHullMember X history q)
      (respects : ∀ z, FixedHullMember X history z → z ∈ p → z ∈ q) : p ⊆ q := by
    intro z hz
    by_contra absent
    let a : Point := ⟨p, hp.constructible⟩
    let b : Point := ⟨q, hq.constructible⟩
    let x : Point := ⟨z, class_mem hp.constructible hz⟩
    have testRead (t : Point) : test.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases t ![a,b]) ↔ t.val ∈ p ∧ t.val ∉ q := by
      dsimp only [test]
      rw [Formula.eval_conjunction, Formula.eval_negation]
      rfl
    have available : ∃ t : Point, test.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases t ![a,b]) :=
      ⟨x, (testRead x).mpr ⟨hz, absent⟩⟩
    have members (i : Fin 2) : FixedHullMember X history (![a,b] i).val := by
      cases i using Fin.cases with
      | zero => exact hp
      | succ i =>
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hq
    obtain ⟨t, inHull, chosen⟩ := w.fixed_hull_exists_witness closed clock pairs onto states test ![a,b] members available
    have value := (testRead t).mp chosen
    exact value.2 (respects _ inHull value.1)
  exact subset_antisymm (subset ha hb (fun t ht => (same t ht).mp)) (subset hb ha (fun t ht => (same t ht).mpr))

/-- A set of hull elements admits a collapse on a set closed under
their predecessors in the hull. Foundation of the ambient model is enough here. -/
theorem Witness.hull_core_local_collapse {B : V} (members : ∀ a ∈ B, FixedHullMember X history a) :
    ∃ A values g : V, B ⊆ A ∧ (∀ a ∈ A, FixedHullMember X history a) ∧
      (∀ a ∈ A, ∀ b, FixedHullMember X history b → b ∈ a → b ∈ A) ∧ MostowskiCollapse A E values g := by
  let transitive := TransitiveClosure.transClosure B
  have classDef : ℒₛₑₜ-predicate[V] (FixedHullMember X history) := by
    letI := (fixedHullMember_defines (V := V)).to_definable
    exact DefinableRel₃.comp (P := FixedHullMember) (DefinableFunction.const X) (DefinableFunction.const history)
      (DefinableFunction.projection 0)
  let A := sep transitive (FixedHullMember X history) classDef
  have reads {a : V} : a ∈ A ↔ a ∈ transitive ∧ FixedHullMember X history a := mem_sep_iff
  have down (a : V) (ha : a ∈ A) (b : V) (hb : FixedHullMember X history b) (before : b ∈ a) : b ∈ A :=
    reads.mpr ⟨(TransitiveClosure.isTransitive_transClosure (x := B)).transitive a (reads.mp ha).1 b before, hb⟩
  have foundation : InternallyWellFounded A E := by
    intro S _ inhabited
    letI := inhabited
    exact SetTheory.foundation S
  have extensional : InternallyExtensional A E := by
    intro a ha b hb same
    apply w.hull_core_extensional closed clock pairs onto states (reads.mp ha).2 (reads.mp hb).2
    intro z hz
    exact ⟨fun h => (same z (down a ha z hz h)).mp h, fun h => (same z (down b hb z hz h)).mpr h⟩
  obtain ⟨values, g, collapse⟩ := mostowski_collapse A E (by definability) foundation extensional
  exact ⟨A, values, g, fun a ha => reads.mpr ⟨TransitiveClosure.self_subset_transClosure a ha, members a ha⟩,
    fun _ ha => (reads.mp ha).2, down, collapse⟩

omit w closed clock pairs onto states in
private theorem membership_wellFounded (A : V) : InternallyWellFounded A E := by
  intro S _ populated
  letI := populated
  exact SetTheory.foundation S

theorem Witness.hull_core_at_unique {p : V} (hp : FixedHullMember X history p) : ∃! x, HullCoreAt X history p x :=
  Collapse.local_collapse_at_unique (fun A _ => membership_wellFounded A)
    (fun _ nodes => w.hull_core_local_collapse closed clock pairs onto states nodes) hp

theorem Witness.hull_core_collapse_equiv : ∃ f : Subtype (FixedHullMember X history) ≃ Subtype (CollapsedHullCore X history),
    (∀ a, HullCoreAt X history a.val (f a).val) ∧ ∀ a b, a.val ∈ b.val ↔ (f a).val ∈ (f b).val :=
  Collapse.class_collapse_equiv (fun A _ => membership_wellFounded A)
    (fun _ nodes => w.hull_core_local_collapse closed clock pairs onto states nodes)

/-- The hull core collapse fixes the base carrier and all its elements. -/
theorem Witness.hull_core_fixes_carrier {p x : V} (hp : p ∈ insert X X) (reads : HullCoreAt X history p x) : x = p := by
  have base := w.fixed_hull_contains_base closed clock pairs onto states
  have transitive : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ
  have closedBase : IsTransitive (insert X X) := by
    constructor
    intro a ha b hb
    rcases mem_insert.mp ha with same | inside
    · exact mem_insert.mpr (.inr (same ▸ hb))
    · exact mem_insert.mpr (.inr (transitive.transitive a inside b hb))
  obtain ⟨A, values, g, includes, nodes, down, collapse⟩ := w.hull_core_local_collapse closed clock pairs onto states base
  obtain ⟨y, _, hit⟩ := exists_of_mem_function collapse.function p (includes p hp)
  have fixed := collapse.fixes_transitive_subset closedBase includes hp hit
  have chosen : HullCoreAt X history p y := ⟨A, values, g, nodes, down, collapse, hit⟩
  exact ((w.hull_core_at_unique closed clock pairs onto states (base p hp)).unique reads chosen).trans fixed

end Hull
end OpenTuring.Theory.I0.Iteration
