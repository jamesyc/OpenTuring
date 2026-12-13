module
public import OpenTuring.SetTheory.Collapse.Mostowski
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerCollapse

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.Collapse
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

structure ClosedRepresentatives (X U S : V) : Prop where
  admissible : ∀ a ∈ S, Admissible X a
  closed : ∀ b ∈ S, ∀ a, Admissible X a → CodeMember U a b → ∃ r ∈ S, CodeEqual U a r

noncomputable def classOf (U S a : V) : V :=
  sep S (CodeEqual U a) (by have eq := equal_definable U; definability)

theorem mem_classOf (U S a b : V) : b ∈ classOf U S a ↔ b ∈ S ∧ CodeEqual U a b := by
  simp only [classOf, mem_sep_iff]

theorem classOf_definable (U S : V) : ℒₛₑₜ-function₁[V] (classOf U S) := by
  let describes (c a : V) := ∀ b, b ∈ c ↔ b ∈ S ∧ CodeEqual U a b
  have defGraph : ℒₛₑₜ-relation[V] describes := by
    have eq := equal_definable U
    unfold describes
    definability
  exact defGraph.of_iff fun v => ⟨fun same => same.symm ▸ mem_classOf U S (v 1),
    fun h => mem_ext_iff.mpr fun b => (h b).trans (mem_classOf U S (v 1) b).symm⟩

noncomputable def quotientClasses (U S : V) : V := repl (classOf U S) (classOf_definable U S) S

theorem mem_quotientClasses (U S C : V) : C ∈ quotientClasses U S ↔ ∃ a ∈ S, C = classOf U S a :=
  repl_spec _

def ClassMember (U A B : V) : Prop := ∃ a ∈ A, ∃ b ∈ B, CodeMember U a b

theorem classMember_definable (U : V) : ℒₛₑₜ-relation[V] (ClassMember U) := by
  have rel := member_definable U
  unfold ClassMember
  definability

variable {X U S : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem self_class (filter : UltrafilterOn X U) (closed : ClosedRepresentatives X U S) {a : V} (ha : a ∈ S) :
    a ∈ classOf U S a :=
  (mem_classOf U S a a).mpr ⟨ha, (equal_iff filter (closed.admissible a ha) (closed.admissible a ha)).mpr rfl⟩

theorem classOf_eq_iff (filter : UltrafilterOn X U) (closed : ClosedRepresentatives X U S)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) : classOf U S a = classOf U S b ↔ CodeEqual U a b := by
  let fa := closed.admissible a ha
  let fb := closed.admissible b hb
  constructor
  · intro eq
    have enters := eq ▸ self_class filter closed ha
    have reversed := ((mem_classOf U S b a).mp enters).2
    exact (equal_iff filter fa fb).mpr ((equal_iff filter fb fa).mp reversed).symm
  · intro eq
    have same := (equal_iff filter fa fb).mp eq
    apply mem_ext_iff.mpr
    intro t
    rw [mem_classOf, mem_classOf]
    apply and_congr_right
    intro ht
    have ft := closed.admissible t ht
    rw [equal_iff filter fa ft, equal_iff filter fb ft, same]

theorem classMember_iff (filter : UltrafilterOn X U) (closed : ClosedRepresentatives X U S)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) : ClassMember U (classOf U S a) (classOf U S b) ↔ CodeMember U a b := by
  constructor
  · rintro ⟨p, inP, q, inQ, member⟩
    obtain ⟨hp, eqP⟩ := (mem_classOf U S a p).mp inP
    obtain ⟨hq, eqQ⟩ := (mem_classOf U S b q).mp inQ
    have left := (equal_iff filter (closed.admissible a ha) (closed.admissible p hp)).mp eqP
    have right := (equal_iff filter (closed.admissible b hb) (closed.admissible q hq)).mp eqQ
    apply (member_iff filter (closed.admissible a ha) (closed.admissible b hb)).mpr
    rw [left, right]
    exact (member_iff filter (closed.admissible p hp) (closed.admissible q hq)).mp member
  · exact fun member => ⟨a, self_class filter closed ha, b, self_class filter closed hb, member⟩

theorem quotientClasses_extensional (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (closed : ClosedRepresentatives X U S) : InternallyExtensional (quotientClasses U S) (ClassMember U) := by
  intro A hA B hB same
  obtain ⟨a, ha, rfl⟩ := (mem_quotientClasses U S A).mp hA
  obtain ⟨b, hb, rfl⟩ := (mem_quotientClasses U S B).mp hB
  apply (classOf_eq_iff filter closed ha hb).mpr
  apply raw_extensionality filter witnesses (closed.admissible a ha) (closed.admissible b hb)
  have transfer (a b : V) (ha : a ∈ S) (hb : b ∈ S) {t : V} (ht : Admissible X t)
      (moves : ∀ C ∈ quotientClasses U S, ClassMember U C (classOf U S a) → ClassMember U C (classOf U S b))
      (before : CodeMember U t a) : CodeMember U t b := by
    obtain ⟨r, hr, same⟩ := closed.closed a ha t ht before
    have rClass := (mem_quotientClasses U S _).mpr ⟨r, hr, rfl⟩
    have equiv := (equal_iff filter ht (closed.admissible r hr)).mp same
    have inA := (member_iff filter ht (closed.admissible a ha)).mp before
    rw [equiv] at inA
    have source := (classMember_iff filter closed hr ha).mpr ((member_iff filter (closed.admissible r hr) (closed.admissible a ha)).mpr inA)
    have out := (classMember_iff filter closed hr hb).mp (moves _ rClass source)
    apply (member_iff filter ht (closed.admissible b hb)).mpr
    rw [equiv]
    exact (member_iff filter (closed.admissible r hr) (closed.admissible b hb)).mp out
  intro t ht
  exact ⟨transfer a b ha hb ht (fun C hC => (same C hC).mp),
    transfer b a hb ha ht (fun C hC => (same C hC).mpr)⟩

/-- An internally well-founded, predecessor-closed set of representatives
has a local collapse of the precise form used in the target definition. -/
theorem local_collapse_of_internal_wf (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (closed : ClosedRepresentatives X U S)
    (wf : InternallyWellFounded (quotientClasses U S) (ClassMember U)) :
    ∃ values graph, LocalCollapse X U S values graph := by
  let classes := quotientClasses U S
  obtain ⟨values, collapsed, collapse⟩ := mostowski_collapse classes (ClassMember U) (classMember_definable U) wf
    (quotientClasses_extensional filter witnesses closed)
  have classIn (a : V) (ha : a ∈ S) : classOf U S a ∈ classes :=
    (mem_quotientClasses U S _).mpr ⟨a, ha, rfl⟩
  let reads (a y : V) := (⟨classOf U S a, y⟩ₖ : V) ∈ collapsed
  let associates (a p : V) := ∃ y, p = (⟨a, y⟩ₖ : V) ∧ reads a y
  have defined : ℒₛₑₜ-relation[V] associates := by
    have classGraph := classOf_definable U S
    unfold associates reads
    definability
  have each (a : V) (ha : a ∈ S) : ∃! p, associates a p := by
    obtain ⟨y, assigned, unique⟩ := exists_unique_of_mem_function collapse.function _ (classIn a ha)
    refine ⟨⟨a, y⟩ₖ, ⟨y, rfl, assigned⟩, ?_⟩
    rintro p ⟨z, rfl, atZ⟩
    rw [unique z atZ]
  obtain ⟨graph, spec⟩ := replacement_rel_exists_of_mem_existsUnique S associates each defined
  have pair (a y : V) : (⟨a, y⟩ₖ : V) ∈ graph ↔ a ∈ S ∧ reads a y := by
    constructor
    · intro given
      obtain ⟨b, hb, z, same, assigned⟩ := (spec _).mp given
      obtain ⟨rfl, rfl⟩ := kpair_inj same
      exact ⟨hb, assigned⟩
    · exact fun h => (spec _).mpr ⟨a, h.1, y, rfl, h.2⟩
  have function : graph ∈ values ^ S := by
    apply mem_function.intro
    · intro p hp
      obtain ⟨a, ha, y, rfl, assigned⟩ := (spec p).mp hp
      exact mem_prod_iff.mpr ⟨a, ha, y, (mem_of_mem_functions collapse.function assigned).2, rfl⟩
    · intro a ha
      obtain ⟨y, atY, unique⟩ := exists_unique_of_mem_function collapse.function _ (classIn a ha)
      exact ⟨y, (pair a y).mpr ⟨ha, atY⟩, fun z hz => unique z ((pair a z).mp hz).2⟩
  have onto : range graph = values := by
    refine subset_antisymm (range_subset_of_mem_function function) fun y inside => ?_
    obtain ⟨c, atY⟩ := mem_range_iff.mp (collapse.onto.symm ▸ inside)
    have inC := (mem_of_mem_functions collapse.function atY).1
    obtain ⟨a, ha, rfl⟩ := (mem_quotientClasses U S c).mp inC
    exact mem_range_of_kpair_mem ((pair a y).mpr ⟨ha, atY⟩)
  refine ⟨values, graph, collapse.transitive, function, onto, closed.admissible, ?_, closed.closed⟩
  intro a ha b hb x y xAt yAt
  have xRead := ((pair a x).mp ((at_iff_mem_kpair _ _ _).mp xAt)).2
  have yRead := ((pair b y).mp ((at_iff_mem_kpair _ _ _).mp yAt)).2
  have compares := collapse.reflects _ _ _ _ xRead yRead
  exact ⟨compares.1.symm.trans (classOf_eq_iff filter closed ha hb),
    compares.2.symm.trans (classMember_iff filter closed ha hb)⟩

theorem value_of_internal_wf (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (closed : ClosedRepresentatives X U S) (wf : InternallyWellFounded (quotientClasses U S) (ClassMember U))
    {a : V} (inside : a ∈ S) : ∃ y, ValueAt X U a y := by
  obtain ⟨values, graph, model⟩ := local_collapse_of_internal_wf filter witnesses closed wf
  obtain ⟨y, _, pair⟩ := exists_of_mem_function model.function a inside
  exact ⟨y, (ultrapower_value_eval X U a y).mpr ⟨S, values, graph, inside, (at_iff_mem_kpair _ _ _).mpr pair, model⟩⟩

end OpenTuring.Theory.I0.Iteration
