module
public import OpenTuring.SetTheory.Collapse.Mostowski
public import Init.Data.Function

public section

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Collapse

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem restrict_collapse {A W values g : V} {R : V → V → Prop}
    (collapse : MostowskiCollapse W R values g) (included : A ⊆ W)
    (closed : ∀ x ∈ A, ∀ y ∈ W, R y x → y ∈ A) :
    MostowskiCollapse A R (range (g ↾ A)) (g ↾ A) := by
  letI := IsFunction.of_mem collapse.function
  have domain : domain (g ↾ A) = A := by
    rw [domain_restrict_eq, domain_eq_of_mem_function collapse.function, inter_eq_right_of_subset included]
  have fn : g ↾ A ∈ range (g ↾ A) ^ A := by
    simpa only [domain] using IsFunction.mem_function (g ↾ A)
  refine ⟨?_, fn, rfl, fun a b x y first second =>
    collapse.reflects a b x y (kpair_mem_restrict_iff.mp first).1 (kpair_mem_restrict_iff.mp second).1⟩
  constructor
  intro y hy x mem
  obtain ⟨b, entry⟩ := mem_range_iff.mp hy
  obtain ⟨base, hb⟩ := kpair_mem_restrict_iff.mp entry
  have yIn := (mem_of_mem_functions collapse.function base).2
  have xIn := collapse.transitive.transitive y yIn x mem
  obtain ⟨a, aEntry⟩ := mem_range_iff.mp (collapse.onto.symm ▸ xIn)
  have aIn := (mem_of_mem_functions collapse.function aEntry).1
  have below := (collapse.reflects a b x y aEntry base).2.mpr mem
  exact mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨aEntry, closed b hb a aIn below⟩)

/-- Local collapses agree wherever their predecessor-closed domains overlap. -/
theorem local_collapses_agree {A B values other g h p x y : V} {R : V → V → Prop}
    (left : MostowskiCollapse A R values g) (right : MostowskiCollapse B R other h)
    (leftClosed : ∀ a ∈ A, ∀ b ∈ B, R b a → b ∈ A)
    (rightClosed : ∀ b ∈ B, ∀ a ∈ A, R a b → a ∈ B)
    (wellFounded : InternallyWellFounded (A ∩ B) R)
    (one : (⟨p,x⟩ₖ : V) ∈ g) (two : (⟨p,y⟩ₖ : V) ∈ h) : x = y := by
  have leftPart := restrict_collapse (A := A ∩ B) left (fun _ hit => (mem_inter_iff.mp hit).1)
    (fun a ha b hb before => mem_inter_iff.mpr ⟨hb, rightClosed a (mem_inter_iff.mp ha).2 b hb before⟩)
  have rightPart := restrict_collapse (A := A ∩ B) right (fun _ hit => (mem_inter_iff.mp hit).2)
    (fun a ha b hb before => mem_inter_iff.mpr ⟨leftClosed a (mem_inter_iff.mp ha).1 b hb before, hb⟩)
  have pIn : p ∈ A ∩ B := mem_inter_iff.mpr
    ⟨(mem_of_mem_functions left.function one).1, (mem_of_mem_functions right.function two).1⟩
  have same := (MostowskiCollapse.unique wellFounded leftPart rightPart).1
  have onLeft : (⟨p,x⟩ₖ : V) ∈ g ↾ (A ∩ B) := kpair_mem_restrict_iff.mpr ⟨one, pIn⟩
  have onRight : (⟨p,y⟩ₖ : V) ∈ h ↾ (A ∩ B) := kpair_mem_restrict_iff.mpr ⟨two, pIn⟩
  letI := IsFunction.of_mem rightPart.function
  exact IsFunction.unique (same ▸ onLeft) onRight

/-- A class collapse can be read on any predecessor-closed set from the class. -/
@[expose] def LocalCollapseAt (P : V → Prop) (R : V → V → Prop) (p x : V) : Prop :=
  ∃ A values g, (∀ a ∈ A, P a) ∧ (∀ a ∈ A, ∀ b, P b → R b a → b ∈ A) ∧
    MostowskiCollapse A R values g ∧ (⟨p,x⟩ₖ : V) ∈ g

theorem LocalCollapseAt.source {P : V → Prop} {R : V → V → Prop} {p x : V} (reads : LocalCollapseAt P R p x) : P p := by
  obtain ⟨A, values, g, nodes, _, collapse, entry⟩ := reads
  exact nodes p (mem_of_mem_functions collapse.function entry).1

section ClassCollapse

variable {P : V → Prop} {R : V → V → Prop}
variable (wellFounded : ∀ A : V, (∀ a ∈ A, P a) → InternallyWellFounded A R)
variable (localCover : ∀ B : V, (∀ p ∈ B, P p) → ∃ A values g : V, B ⊆ A ∧ (∀ a ∈ A, P a) ∧
  (∀ a ∈ A, ∀ b, P b → R b a → b ∈ A) ∧ MostowskiCollapse A R values g)

include wellFounded localCover

theorem local_collapse_at_unique {p : V} (hp : P p) : ∃! x, LocalCollapseAt P R p x := by
  obtain ⟨A, values, g, covers, nodes, down, collapse⟩ := localCover ({p} : V) fun q hq =>
    (mem_singleton_iff.mp hq).symm ▸ hp
  obtain ⟨x, _, hit⟩ := exists_of_mem_function collapse.function p (covers p (mem_singleton_iff.mpr rfl))
  refine ⟨x, ⟨A, values, g, nodes, down, collapse, hit⟩, fun y reads => ?_⟩
  obtain ⟨B, other, h, types, predecessors, otherCollapse, entry⟩ := reads
  exact local_collapses_agree otherCollapse collapse
    (fun a ha b hb before => predecessors a ha b (nodes b hb) before)
    (fun b hb a ha before => down b hb a (types a ha) before)
    (wellFounded _ (fun a ha => types a (mem_inter_iff.mp ha).1)) entry hit

/-- Equality and the relation are read from one local collapse on
the pair, independently of the original choices of sets. -/
theorem local_collapse_at_reflects {p q x y : V} (one : LocalCollapseAt P R p x) (two : LocalCollapseAt P R q y) :
    (p = q ↔ x = y) ∧ (R p q ↔ x ∈ y) := by
  have paired (a : V) (ha : a ∈ ({p,q} : V)) : P a := by
    rcases mem_insert.mp ha with same | tail
    · exact same.symm ▸ one.source
    · exact (mem_singleton_iff.mp tail).symm ▸ two.source
  obtain ⟨A, values, g, covers, nodes, down, collapse⟩ := localCover ({p,q} : V) paired
  have hp := covers p (mem_insert.mpr (.inl rfl))
  have hq := covers q (mem_insert.mpr (.inr (mem_singleton_iff.mpr rfl)))
  obtain ⟨u, _, atP⟩ := exists_of_mem_function collapse.function p hp
  obtain ⟨v, _, atQ⟩ := exists_of_mem_function collapse.function q hq
  have left := (local_collapse_at_unique wellFounded localCover one.source).unique ⟨A,values,g,nodes,down,collapse,atP⟩ one
  have right := (local_collapse_at_unique wellFounded localCover two.source).unique ⟨A,values,g,nodes,down,collapse,atQ⟩ two
  exact collapse.reflects p q x y (left ▸ atP) (right ▸ atQ)

theorem class_collapse_equiv : ∃ f : Subtype P ≃ {x : V // ∃ p, LocalCollapseAt P R p x},
    (∀ a, LocalCollapseAt P R a.val (f a).val) ∧ ∀ a b, R a.val b.val ↔ (f a).val ∈ (f b).val := by
  classical
  let read (p : Subtype P) := local_collapse_at_unique wellFounded localCover p.property
  let value (p : Subtype P) := Classical.choose (read p)
  have atValue (p : Subtype P) : LocalCollapseAt P R p.val (value p) := (Classical.choose_spec (read p)).1
  let f (p : Subtype P) : {x : V // ∃ p, LocalCollapseAt P R p x} := ⟨value p, p.val, atValue p⟩
  have injective : Function.Injective f := by
    intro a b same
    have compares := local_collapse_at_reflects wellFounded localCover (atValue a) (atValue b)
    exact Subtype.ext (compares.1.mpr (congrArg Subtype.val same))
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨p, present⟩ := x.property
    let a : Subtype P := ⟨p,present.source⟩
    exact ⟨a, Subtype.ext ((read a).unique (atValue a) present)⟩
  exact ⟨Equiv.ofBijective f ⟨injective,onto⟩, atValue, fun a b =>
    (local_collapse_at_reflects wellFounded localCover (atValue a) (atValue b)).2⟩

end ClassCollapse
end OpenTuring.SetTheory.Collapse
