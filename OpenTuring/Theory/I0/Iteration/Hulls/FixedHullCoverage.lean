module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Hulls.HullLiftAgreement

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage relativeConstructibleStage_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Classes (relativeConstructibleStageDef)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def hullMembership (X a p x : V) : Prop :=
  x ∈ definableHull (insert p (insert X X)) (relativeConstructibleStage X a)

private def hullMembershipDef : SetTheorySemisentence 4 :=
  “X a p x. ∃ S B D H, !relativeConstructibleStageDef S X a ∧ !insert.dfn B X X ∧ !insert.dfn D p B ∧
    !definableHullDef H D S ∧ x ∈ H”

private theorem hullMembership_defines : ℒₛₑₜ-relation₄[V] hullMembership via hullMembershipDef :=
  .mk fun v => by simp [hullMembershipDef, hullMembership, relativeConstructibleStage_defines.iff,
    insert.defined.iff, definableHull_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private theorem hullMembership_iff {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (transitive : IsTransitive X) (b z y : ConstructiblePoint X) (ordinal : IsOrdinal b) :
    hullMembership (basePoint X) b z y ↔ hullMembership X b.val z.val y.val := by
  let Point := ConstructiblePoint X
  let C := basePoint X
  let β := ((TransitiveClass.ordinal_iff b).mp ordinal).toOrdinal
  have stage : (relativeConstructibleStage C b).val = relativeConstructibleStage X b.val :=
    TransitiveClass.stage_val_at_ambient_ordinal C transitive (OpenTuring.SetTheory.Classes.ordinal_in_class X) β
  have support : (insert z (insert C C) : Point).val = insert z.val (insert X X) := fixed_hull_support_val C z
  change y.val ∈ (definableHull (insert z (insert C C)) (relativeConstructibleStage C b)).val ↔
    y.val ∈ definableHull (insert z.val (insert X X)) (relativeConstructibleStage X b.val)
  rw [definableHull_val, support, stage]

/-- The uncollapse commutes with all finite iterates. Pulling the fixed
supports of a hull back along it therefore covers the entire constructible model. -/
theorem Witness.fixed_hulls_cover {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (x : ConstructiblePoint X) : FixedHullMember X history x.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  obtain ⟨e, elementary, reads⟩ := w.hull_uncollapse closed clock pairs onto states
  let i : Point → Point := Subtype.val ∘ e
  have injective : Function.Injective i := fun _ _ h => e.injective (Subtype.ext h)
  have fixedC : i C = C := w.hull_uncollapse_fixes_carrier closed clock pairs onto states reads (mem_insert.mpr (.inl rfl))
  have fixedPreimage (a : Point) (fixed : FixedByIteration X history (i a).val) :
      FixedByIteration X history a.val := by
    intro n hn
    obtain ⟨crit,j⟩ := (states n hn).2
    have commutes : i (j.classMap a) = j.classMap (i a) :=
      w.hull_uncollapse_commutes closed clock pairs onto states hn j elementary reads a
    have imageFixed : j.classMap (i a) = i a := Subtype.ext (j.classMap_value (i a) _ (fixed n hn))
    have same := injective (commutes.trans imageFixed)
    simpa only [same] using j.classMap_at a
  obtain ⟨a,p,aFixed,pFixed,member⟩ := (e x).property
  have aConstructible := OpenTuring.SetTheory.Classes.ordinal_in_class X aFixed.1.toOrdinal
  have aIn := w.fixed_hull_contains_parameters closed clock pairs onto states
    (p := a) ⟨aConstructible,aFixed.2⟩ a (mem_insert.mpr (.inl rfl))
  have pIn := w.fixed_hull_contains_parameters closed clock pairs onto states pFixed p (mem_insert.mpr (.inl rfl))
  let aPoint : FixedHullPoint X history := ⟨⟨a,aConstructible⟩, aIn⟩
  let pPoint : FixedHullPoint X history := ⟨⟨p,pFixed.1⟩, pIn⟩
  let α := e.symm aPoint
  let param := e.symm pPoint
  have preA : i α = aPoint.val := congrArg Subtype.val (e.apply_symm_apply aPoint)
  have preP : i param = pPoint.val := congrArg Subtype.val (e.apply_symm_apply pPoint)
  have ordA : IsOrdinal (i α) := preA.symm ▸ (TransitiveClass.ordinal_iff aPoint.val).mpr aFixed.1
  have αOrd : IsOrdinal α := (SetTheoryMap.relation elementary IsOrdinal.defined ![α]).mpr ordA
  have transitive : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ
  have target : hullMembership C (i α) (i param) (i x) := by
    apply (hullMembership_iff transitive (i α) (i param) (i x) ordA).mpr
    rw [preA, preP]
    change (e x).val.val ∈ definableHull (insert p (insert X X)) (relativeConstructibleStage X a)
    exact member
  have original : hullMembership C α param x := by
    apply (SetTheoryMap.relation elementary hullMembership_defines ![C,α,param,x]).mpr
    change hullMembership (i C) (i α) (i param) (i x)
    simpa only [fixedC] using target
  exact ⟨α.val, param.val, ⟨(TransitiveClass.ordinal_iff α).mp αOrd, fixedPreimage α (by simpa only [preA] using aFixed.2)⟩,
    ⟨param.property, fixedPreimage param (by simpa only [preP] using pFixed.2)⟩,
    (hullMembership_iff transitive α param x αOrd).mp original⟩

/-- In the exact internally finite iteration, every ambient ordinal is
fixed by all sufficiently late maps. -/
theorem Witness.iteration_ordinals_eventually_fixed {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (start : znth history 0 = (⟨U, graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧ Advances X (znth history n) (znth history (SetTheory.succ n)))
    (α : Ordinal V) : ∃ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → MapAt X (kpair.π₁ (znth history m)) α.val α.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let x : Point := ⟨α.val, OpenTuring.SetTheory.Classes.ordinal_in_class X α⟩
  obtain ⟨a, p, fa, fp, contained⟩ := w.fixed_hulls_cover closed clock pairs onto (fun n hn => (each n hn).1) x
  let index : Point := ⟨a, OpenTuring.SetTheory.Classes.ordinal_in_class X fa.1.toOrdinal⟩
  let support : Point := ⟨p, fp.1⟩
  have ordinal : IsOrdinal index := (TransitiveClass.ordinal_iff index).mpr fa.1
  have transitive : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ
  have inHull := (hullMembership_iff transitive index support x ordinal).mpr contained
  obtain ⟨n, hn, fixed⟩ := w.fixed_hull_ordinals_stabilize closed start each index support fa.2 fp.2 x inHull
    ((TransitiveClass.ordinal_iff x).mpr α.ordinal)
  have omega := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)
  refine ⟨n.val, omega ▸ (show n.val ∈ (ω : Point).val from hn), fun m hm later => ?_⟩
  let t : Point := ⟨m, class_mem (ω : Point).property (omega.symm ▸ hm)⟩
  exact fixed t (show t.val ∈ (ω : Point).val from omega.symm ▸ hm) later

end OpenTuring.Theory.I0.Iteration
