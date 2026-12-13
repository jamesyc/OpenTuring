module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.SetTheory.Classes.Coded.Extension
public import OpenTuring.Theory.I0.Iteration.Limit.StableDiagonalGraph

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy TransitiveClosure


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem iterated_union_defined (x : V) : ℒₛₑₜ-function₁[V] (itersUnion.result ![x]) := by
  refine ⟨⟨itersUnionBlueprint.resultDef.emb/[#0, #1, &x], ?_⟩⟩
  intro v
  simp [itersUnion.result_defined (V := V).iff ![v 0,v 1,x]]
  simp [Matrix.vec_single_eq_const]

/-- Models with the ambient natural numbers compute the transitive closure
by taking the same finite iterates of union. -/
theorem class_transClosure_val {P : V → Prop} [TransitiveClass P] [TransitiveClass.ContainsOmega P]
    [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (a : Subtype P) :
    (transClosure a).val = transClosure a.val := by
  let Point := Subtype P
  have omega := TransitiveClass.omega_val (TransitiveClass.ContainsOmega.omega_mem (P := P))
  let nat (i : V) (hi : i ∈ (ω : V)) : Point := ⟨i,TransitiveClass.mem (ω : Point).property (omega.symm ▸ hi)⟩
  have natIn (i : V) (hi : i ∈ (ω : V)) : nat i hi ∈ (ω : Point) := (show i ∈ (ω : Point).val from omega.symm ▸ hi)
  obtain ⟨t,_,_,read⟩ := sequence_of_natural_function (itersUnion.result ![a]) (iterated_union_defined a)
  have reads (i : Point) (hi : i ∈ (ω : Point)) :
      znth t.val i.val = (itersUnion.result ![a] i).val :=
    (class_znth_val t i).symm.trans (congrArg Subtype.val (read i hi))
  have agree : ∀ i ∈ (ω : V), znth t.val i = itersUnion.result ![a.val] i := by
    apply naturalNumber_induction (fun i => znth t.val i = itersUnion.result ![a.val] i) ?_ ?_ ?_
    · have := iterated_union_defined a.val
      definability
    · have zero : (0 : Point).val = (0 : V) := TransitiveClass.ofNat_val 0
      have h := reads (0 : Point) zero_mem_ω
      rw [zero,itersUnion.result_zero] at h
      rw [itersUnion.result_zero]
      exact h
    · intro i hi ih
      let q := nat i hi
      have after := reads (SetTheory.succ q) (ω_succ_closed (natIn i hi))
      rw [TransitiveClass.succ_val,itersUnion.result_succ ![a] (natIn i hi)] at after
      change znth t.val (SetTheory.succ i) = (⋃ˢ (itersUnion.result ![a] q)).val at after
      rw [class_sUnion_val,← reads q (natIn i hi)] at after
      rw [itersUnion.result_succ ![a.val] hi]
      exact after.trans (congrArg SetTheory.sUnion ih)
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    let x : Point := ⟨z,TransitiveClass.mem (transClosure a).property hz⟩
    obtain ⟨n,hn,mem⟩ := mem_transClosure_iff.mp (show x ∈ transClosure a from hz)
    have hi : n.val ∈ (ω : V) := omega ▸ (show n.val ∈ (ω : Point).val from hn)
    exact mem_transClosure_iff.mpr ⟨n.val,hi,((reads n hn).symm.trans (agree n.val hi)) ▸ (show z ∈ (itersUnion.result ![a] n).val from mem)⟩
  · intro hz
    obtain ⟨i,hi,mem⟩ := mem_transClosure_iff.mp hz
    let q := nat i hi
    have inside : z ∈ (itersUnion.result ![a] q).val := ((agree i hi).symm.trans (reads q (natIn i hi))) ▸ mem
    let x : Point := ⟨z,TransitiveClass.mem (itersUnion.result ![a] q).property inside⟩
    exact (mem_transClosure_iff.mpr ⟨q,natIn i hi,inside⟩ : x ∈ transClosure a)

theorem class_extensionBase_val {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (a k : ConstructiblePoint X) :
    (extensionBase a k).val = extensionBase a.val k.val := by
  unfold extensionBase
  rw [class_transClosure_val]
  change transClosure (insert a {k} : ConstructiblePoint X).val = transClosure (insert a.val {k.val})
  rw [TransitiveClass.insert_val,TransitiveClass.singleton_val]

private theorem extension_base_member {P : V → Prop} [TransitiveClass P] {Y k : V}
    (oldY : P Y) (entries : ∀ z ∈ k, P z) : ∀ z ∈ extensionBase Y k, z = k ∨ P z := by
  let B := extensionBase Y k
  let old := sep B P (TransitiveClass.defined (P := P))
  let T := insert k old
  have inside {x : V} : x ∈ old ↔ x ∈ B ∧ P x := mem_sep_iff
  have trB : IsTransitive B := isTransitive_transClosure
  have kIn : k ∈ B := self_subset_transClosure (x := ({Y,k} : V)) k (by simp)
  have yIn : Y ∈ B := self_subset_transClosure (x := ({Y,k} : V)) Y (by simp)
  have trT : IsTransitive T := by
    constructor
    intro p hp z hz
    apply mem_insert.mpr
    right
    rcases mem_insert.mp hp with rfl | oldP
    · exact inside.mpr ⟨trB.transitive _ kIn _ hz,entries _ hz⟩
    · obtain ⟨pB,hp⟩ := inside.mp oldP
      exact inside.mpr ⟨trB.transitive _ pB _ hz,TransitiveClass.mem hp hz⟩
  have sub : ({Y,k} : V) ⊆ T := by
    intro x hx
    rcases mem_insert.mp hx with rfl | singleton
    · exact mem_insert.mpr (.inr (inside.mpr ⟨yIn,oldY⟩))
    · exact mem_insert.mpr (.inl (mem_singleton_iff.mp singleton))
  have bound := transClosure_monotonic sub
  rw [transClosure_eq_self_iff.mpr trT] at bound
  intro z hz
  rcases mem_insert.mp (bound z hz) with rfl | prev
  · exact Or.inl rfl
  · exact Or.inr (inside.mp prev).2

variable {height κ W X U graph history square Y k : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (start : znth history 0 = (⟨U,graph⟩ₖ : V))
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto start each

/-- Only the adjoined graph can be a new point of the base. Separation
inside the base bounds the transitive set of old points needed here. -/
theorem Witness.stable_extension_base (oldY : AmbientCollapsed X history Y)
    (knownK : RelativeConstructible X k) (stableK : EventuallyFixed X history k)
    (entries : ∀ p ∈ k, AmbientCollapsed X history p) :
    RelativeConstructible X (extensionBase Y k) ∧ EventuallyFixed X history (extensionBase Y k) ∧
      ∀ z ∈ extensionBase Y k, EventuallyFixed X history z := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  obtain ⟨y,hy,_⟩ := (w.inner_limit_model_iff closed clock pairs onto each start Y).mp oldY
  let g : Point := ⟨k,knownK⟩
  let b := extensionBase y g
  have name : b.val = extensionBase Y k := (class_extensionBase_val y g).trans (congrArg (fun a => extensionBase a k) hy)
  have stableY := w.first_limit_point_stable closed clock pairs onto start each oldY
  have stable : EventuallyFixed X history b.val := by
    apply (stableY.and stableK).mono
    intro i hi both
    let j := (each i hi).1.2.choose_spec
    have jy : j.classMap y = y := Subtype.ext (j.classMap_value y y.val (hy.symm ▸ both.1))
    have jg : j.classMap g = g := Subtype.ext (j.classMap_value g k both.2)
    have sing : j.classMap ({g} : Point) = {j.classMap g} :=
      SetTheoryMap.preservesFunction j.classMap_elementary singleton.defined ![g]
    have pair : j.classMap ({y,g} : Point) = {j.classMap y,j.classMap g} := by
      change j.classMap (insert y {g}) = insert (j.classMap y) {j.classMap g}
      rw [← sing]
      exact SetTheoryMap.preservesFunction j.classMap_elementary insert.defined ![y,({g} : Point)]
    have fixed : j.classMap b = b := by
      change j.classMap (transClosure ({y,g} : Point)) = transClosure ({y,g} : Point)
      rw [show j.classMap (transClosure ({y,g} : Point)) = transClosure (j.classMap ({y,g} : Point)) from
        SetTheoryMap.preservesFunction j.classMap_elementary transClosure.defined ![({y,g} : Point)],pair,jy,jg]
    have mapped := j.classMap_at b
    rw [fixed] at mapped
    exact mapped
  refine ⟨name ▸ b.property,name ▸ stable,?_⟩
  intro z hz
  rcases extension_base_member oldY entries z hz with eq | old
  · exact eq.symm ▸ stableK
  · exact w.first_limit_point_stable closed clock pairs onto start each old

/-- In particular the power-set restriction requires no separate
assumption on its entries: they lie in the old product of its domain. -/
theorem Witness.stable_diagonal_extension_base {D : V} (oldY : AmbientCollapsed X history Y)
    (oldD : AmbientCollapsed X history D) (fn : k ∈ D ^ D)
    (reads : ∀ a ∈ D, ∀ b, (⟨a,b⟩ₖ : V) ∈ k ↔ DiagonalAt X history a b) :
    RelativeConstructible X (extensionBase Y k) ∧ EventuallyFixed X history (extensionBase Y k) ∧
      ∀ z ∈ extensionBase Y k, EventuallyFixed X history z := by
  have wf := w.ambient_limit_wellFounded closed clock pairs onto each
  let states := fun i hi => (each i hi).1
  letI := w.ambient_collapsed_nonempty closed clock pairs onto states wf
  letI := w.ambient_collapsed_zf closed clock pairs onto states wf
  let d : Subtype (AmbientCollapsed X history) := ⟨D,oldD⟩
  obtain ⟨known,stable⟩ := w.stable_diagonal_restriction closed clock pairs onto start each oldD fn reads
  apply w.stable_extension_base closed clock pairs onto start each oldY known stable
  intro p hp
  exact TransitiveClass.mem (d ×ˢ d).property ((class_product_val d d).symm ▸ subset_prod_of_mem_function fn p hp)

end OpenTuring.Theory.I0.Iteration
