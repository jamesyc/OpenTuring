module
public import OpenTuring.Theory.I0.Iteration.BoundedUltrapower
public import OpenTuring.SetTheory.Choice.DependentChoice

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair At_definable)

open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Collapse
open OpenTuring.SetTheory.Graphs (functionGraphOver functionGraphOver_apply functionGraphOver_function)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X U S : V}

local notation "E" => (fun (x y : V) => x ∈ y)

private def MembershipAt (a b t : V) : Prop := ∃ x y, At E a t x ∧ At E b t y ∧ x ∈ y

private noncomputable def membershipSet (X a b : V) : V :=
  sep X (MembershipAt a b) (by have reads := At_definable (V := V); unfold MembershipAt; definability)

private theorem mem_membershipSet (X a b t : V) : t ∈ membershipSet X a b ↔ t ∈ X ∧ MembershipAt a b t := by
  simp only [membershipSet, mem_sep_iff]

private theorem membershipSet_definable (X : V) : ℒₛₑₜ-function₂[V] (membershipSet X) := by
  let describes (q a b : V) := ∀ t, t ∈ q ↔ t ∈ X ∧ MembershipAt a b t
  have defGraph : ℒₛₑₜ-relation₃[V] describes := by
    have reads := At_definable (V := V)
    unfold describes MembershipAt
    definability
  exact defGraph.of_iff fun v => ⟨fun eq => eq.symm ▸ mem_membershipSet X (v 1) (v 2),
    fun h => mem_ext_iff.mpr fun t => (h t).trans (mem_membershipSet X (v 1) (v 2) t).symm⟩

variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem measured_membership (filter : UltrafilterOn X U) {a b : V}
    (ha : Admissible X a) (hb : Admissible X b) (ab : CodeMember U a b) : membershipSet X a b ∈ U := by
  obtain ⟨f, rfl⟩ := (representative_eval X a).mp ha
  obtain ⟨g, rfl⟩ := (representative_eval X b).mp hb
  let values := binaryEvent f g (fun a b => a ∈ b) (by definability)
  have eq : membershipSet X f.graph.val g.graph.val = values.val := by
    apply mem_ext_iff.mpr
    intro t
    constructor
    · intro yes
      obtain ⟨inX, trueAt⟩ := (mem_membershipSet _ _ _ _).mp yes
      let point : ConstructiblePoint X := ⟨t, class_mem (base_in_class X) inX⟩
      exact (mem_binaryEvent f g _ _ point).mpr ⟨inX, (values_member f g point inX).mp trueAt⟩
    · intro yes
      let point : ConstructiblePoint X := ⟨t, class_mem values.property yes⟩
      obtain ⟨inX, trueAt⟩ := (mem_binaryEvent f g _ _ point).mp yes
      exact (mem_membershipSet _ _ _ _).mpr ⟨inX, (values_member f g point inX).mpr trueAt⟩
  rw [eq]
  exact (ultrapower_membership_event U filter f g).mp ab

/-- Countable completeness measured by sequences that are sets in the
ambient model. Nonempty intersection is sufficient for well-foundedness. -/
@[expose] def InternallyCountablyComplete (U : V) : Prop :=
  ∀ family ∈ U ^ (ω : V), ∃ t, ∀ n ∈ (ω : V), ∀ A, (⟨n, A⟩ₖ : V) ∈ family → t ∈ A

/-- A descending sequence of classes would give an internal descending
membership sequence at a point in the intersection of its truth sets. -/
theorem quotientClasses_wellFounded (filter : UltrafilterOn X U) (closed : ClosedRepresentatives X U S)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V) (complete : InternallyCountablyComplete U) :
    InternallyWellFounded (quotientClasses U S) (ClassMember U) := by
  classical
  intro bad bounded present
  by_contra noMin
  let codes := ⋃ˢ bad
  have representative (c : V) (hc : c ∈ bad) : ∃ a ∈ S, c = classOf U S a :=
    (mem_quotientClasses U S c).mp (bounded c hc)
  have contains (a : V) (ha : a ∈ S) : a ∈ classOf U S a :=
    (mem_classOf U S a a).mpr ⟨ha, (equal_iff filter (closed.admissible a ha) (closed.admissible a ha)).mpr rfl⟩
  have codesBounded : codes ⊆ S := by
    intro a ha
    obtain ⟨c, hc, hasA⟩ := mem_sUnion_iff.mp ha
    obtain ⟨r, _, rfl⟩ := representative c hc
    exact ((mem_classOf U S r a).mp hasA).1
  have serial (a : V) (ha : a ∈ codes) : ∃ b ∈ codes, CodeMember U b a := by
    obtain ⟨c, hc, aIn⟩ := mem_sUnion_iff.mp ha
    obtain ⟨r, hr, rfl⟩ := representative c hc
    obtain ⟨hA, equal⟩ := (mem_classOf U S r a).mp aIn
    have same := (classOf_eq_iff filter closed hr hA).mpr equal
    have prev : ∃ d ∈ bad, ClassMember U d (classOf U S r) := by
      by_contra none
      exact noMin ⟨_, hc, fun d hd left => none ⟨d, hd, left⟩⟩
    obtain ⟨d, hd, before⟩ := prev
    obtain ⟨b, hb, rfl⟩ := representative d hd
    rw [same] at before
    exact ⟨b, mem_sUnion_iff.mpr ⟨_, hd, contains b hb⟩, (classMember_iff filter closed hb hA).mp before⟩
  obtain ⟨startClass, atStart⟩ := present.nonempty
  obtain ⟨start, startIn, rfl⟩ := representative startClass atStart
  have nonempty : start ∈ codes := mem_sUnion_iff.mpr ⟨_, atStart, contains start startIn⟩
  let edge := sep (codes ×ˢ codes) (fun p => ∃ a b : V, p = ⟨a, b⟩ₖ ∧ CodeMember U b a) (by
    have read := member_definable U
    definability)
  have reads (a b : V) : (⟨a, b⟩ₖ : V) ∈ edge ↔ (a ∈ codes ∧ b ∈ codes) ∧ CodeMember U b a := by
    simp [edge, kpair_iff, and_assoc]
  obtain ⟨chain, function, _, decreases⟩ := dc edge codes start (fun _ h => (mem_sep_iff.mp h).1) nonempty
    (fun a ha => by obtain ⟨b, hb, next⟩ := serial a ha; exact ⟨b, hb, (reads a b).mpr ⟨⟨ha, hb⟩, next⟩⟩)
  have seq : Seq chain := Seq.seq_iff.mpr ⟨IsFunction.of_mem function,
    (domain_eq_of_mem_function function).symm ▸ (Ordinal.ω (V := V)).ordinal⟩
  have length : lh chain = (ω : V) := seq.domain_eq.symm.trans (domain_eq_of_mem_function function)
  have entry (n : V) (hn : n ∈ (ω : V)) : (⟨n, znth chain n⟩ₖ : V) ∈ chain := seq.znth (length.symm ▸ hn)
  have admissible (n : V) (hn : n ∈ (ω : V)) : Admissible X (znth chain n) :=
    closed.admissible _ (codesBounded _ (mem_of_mem_functions function (entry n hn)).2)
  let F (n : V) := membershipSet X (znth chain (SetTheory.succ n)) (znth chain n)
  have bound (n : V) (hn : n ∈ (ω : V)) : F n ∈ U := by
    have next := ω_succ_closed hn
    exact measured_membership filter (admissible _ next) (admissible _ hn)
      ((reads _ _).mp (decreases n hn _ _ (entry n hn) (entry _ next))).2
  have defined : ℒₛₑₜ-function₁[V] F := by
    have graphs := membershipSet_definable X
    unfold F
    definability
  let family := functionGraphOver (ω : V) F defined
  obtain ⟨t, everywhere⟩ := complete family (functionGraphOver_function _ _ F defined bound)
  have trueAt (n : V) (hn : n ∈ (ω : V)) : t ∈ X ∧ MembershipAt (znth chain (SetTheory.succ n)) (znth chain n) t :=
    (mem_membershipSet _ _ _ _).mp (everywhere n hn (F n)
      ((functionGraphOver_apply (ω : V) F defined n (F n)).mpr ⟨hn, rfl⟩))
  let assigned (n y : V) := At E (znth chain n) t y
  have assignmentDef : ℒₛₑₜ-relation[V] assigned := by
    have read := At_definable (V := V)
    unfold assigned
    definability
  have actualFunction (n : V) (hn : n ∈ (ω : V)) : znth chain n ∈ range (znth chain n) ^ X := by
    obtain ⟨f, eq⟩ := (representative_eval X _).mp (admissible n hn)
    rw [← eq]
    exact f.total
  have inX := (trueAt 0 zero_mem_ω).1
  have unique (n : V) (hn : n ∈ (ω : V)) : ∃! y, assigned n y := by
    simpa only [assigned, at_iff_mem_kpair] using exists_unique_of_mem_function (actualFunction n hn) t inX
  obtain ⟨values, image⟩ := replacement_rel_exists_of_mem_existsUnique (ω : V) assigned unique assignmentDef
  obtain ⟨startValue, initial⟩ := (unique 0 zero_mem_ω).exists
  letI : IsNonempty values := ⟨startValue, (image _).mpr ⟨0, zero_mem_ω, initial⟩⟩
  obtain ⟨y, least, minimal⟩ := SetTheory.foundation values
  obtain ⟨n, hn, yAt⟩ := (image y).mp least
  obtain ⟨x, z, xAt, zAt, prior⟩ := (trueAt n hn).2
  have same : z = y := (unique n hn).unique zAt yAt
  exact minimal x ((image _).mpr ⟨SetTheory.succ n, ω_succ_closed hn, xAt⟩) (same ▸ prior)

/-- Under internal countable completeness, each admissible function has
one of the target's local values. -/
theorem local_values_of_countably_complete (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V) (complete : InternallyCountablyComplete U) (a : V)
    (eligible : Admissible X a) : ∃ y, ValueAt X U a y := by
  obtain ⟨S, inside, closed⟩ := bounded_predecessor_set filter eligible
  exact value_of_internal_wf filter witnesses closed (quotientClasses_wellFounded filter closed dc complete) inside

end OpenTuring.Theory.I0.Iteration
