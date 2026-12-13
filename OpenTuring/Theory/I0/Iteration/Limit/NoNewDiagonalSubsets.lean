module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.DefinablePullbacks
public import OpenTuring.Theory.I0.Iteration.Limit.TailCollapseExtensionStable

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.FirstOrder.MembershipFragment

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def packPullback (C seed a s B : V) : V :=
  ⟨⟨C,seed⟩ₖ,⟨a,⟨s,B⟩ₖ⟩ₖ⟩ₖ

private def pullbackTest : SetTheorySemisentence 2 :=
  “x p. ∃ l r d C seed a s B z, !kpair.dfn p l r ∧ !kpair.dfn l C seed ∧ !kpair.dfn r a d ∧
    !kpair.dfn d s B ∧ !isEmpty z ∧ ∃ y ∈ B, !hullLimitValueDef C seed a s z x y”

private theorem pullbackTest_eval (C seed a s B x : V) : pullbackTest.Evalb ![x,packPullback C seed a s B] ↔
    ∃ y ∈ B, HullLimitValue C seed a s 0 x y := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  simp [pullbackTest,packPullback,kpair.defined.iff,kpair_iff,empty.iff,hullLimitValue_defines.iff,
    zero_def,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (start : znth history 0 = (⟨U,graph⟩ₖ : V))
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto each

/-- Every eventually fixed constructible subset of the limit carrier
is already a member of the limit. Take its component pullbacks after
it stabilizes, using the same hull coordinates from each later seed. -/
theorem Witness.stable_subset_in_limit {Y S : V} (carrier : LimitValueAt X history 0 X Y) (sub : S ⊆ Y)
    (belongs : RelativeConstructible X S) (stable : EventuallyFixed X history S) : AmbientCollapsed X history S := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let B : Point := ⟨S,belongs⟩
  obtain ⟨n,hn,stays⟩ := stable
  obtain ⟨a,s,fa,fs,uniform⟩ := w.uniform_carrier_limit_values closed clock pairs onto each
  let state (i : V) (hi : i ∈ (ω : V)) := (each i hi).1.2.choose_spec
  let seed (i : V) (hi : i ∈ (ω : V)) : Point := ⟨_,(state i hi).proper⟩
  let param (i : V) := packPullback X (kpair.π₂ (znth history i)) a.val s.val S
  let packed (i : V) (hi : i ∈ (ω : V)) := packPullback C (seed i hi) a s B
  have defParam : ℒₛₑₜ-function₁[V] param := by unfold param packPullback; definability
  have valEq (i : V) (hi : i ∈ (ω : V)) : (packed i hi).val = param i := by
    simp only [packed,param,packPullback,class_kpair_val,C,basePoint,seed,B]
  have current : LimitValueAt X history n X Y :=
    w.limit_value_along closed clock pairs onto each zero_mem_ω (fun _ => X) (DefinableFunction.const X)
      (fun _ _ _ => base_in_class X) (fun i hi _ => (state i hi).fixesCarrier) carrier n hn (empty_subset _)
  apply w.subset_from_uniform_definition closed clock pairs onto each hn current sub pullbackTest param defParam
  · intro i hi _
    exact valEq i hi ▸ (packed i hi).property
  · intro i hi late
    let j := state i hi
    have advance : j.classMap (seed i hi) = seed (SetTheory.succ i) (ω_succ_closed hi) :=
      Subtype.ext (j.classMap_value _ _ (each i hi).2.2.1)
    have pair (u v : Point) : j.classMap (⟨u,v⟩ₖ : Point) = (⟨j.classMap u,j.classMap v⟩ₖ : Point) :=
      SetTheoryMap.preservesFunction j.classMap_elementary kpair.defined ![u,v]
    have image : j.classMap (packed i hi) = packed (SetTheory.succ i) (ω_succ_closed hi) := by
      simp only [packed,packPullback,pair,show j.classMap C = C from j.classMap_carrier,advance,
        show j.classMap a = a from Subtype.ext (j.classMap_value a _ (fa.2 i hi)),
        show j.classMap s = s from Subtype.ext (j.classMap_value s _ (fs i hi)),
        show j.classMap B = B from Subtype.ext (j.classMap_value B _ (stays i hi late))]
    have atP := j.classMap_at (packed i hi)
    rwa [image,valEq i hi,valEq _ (ω_succ_closed hi)] at atP
  · intro i hi _ t ht y atY
    let u : Point := ⟨t,class_mem (base_in_class X) ht⟩
    have env : (fun j : Fin 2 => (![u,packed i hi] j).val) = ![t,param i] := by
      funext j; fin_cases j
      · rfl
      · exact valEq i hi
    rw [← env]
    apply (inConstructible_iff pullbackTest ![u,packed i hi]).trans
    apply (pullbackTest_eval C (seed i hi) a s B u).trans
    obtain ⟨j,reads,_⟩ := w.first_limit_elementary closed clock pairs onto each hi
    have yName := (reads u y).mp atY
    have read (v : Point) := uniform i hi u (mem_insert.mpr (.inr ht)) v
    constructor
    · rintro ⟨v,hv,edge⟩
      have eq := ((reads u v.val).mp ((read v).mp edge)).trans yName.symm
      exact (congrArg (fun z : V => z ∈ S) eq).mp hv
    · intro hy
      let v : Point := ⟨y,class_mem belongs hy⟩
      exact ⟨v,hy,(read v).mpr atY⟩

include start in
theorem Witness.no_new_diagonal_subsets {Y D k : V} (carrier : LimitValueAt X history 0 X Y)
    (oldY : AmbientCollapsed X history Y) (oldD : AmbientCollapsed X history D) (fn : k ∈ D ^ D)
    (reads : ∀ a ∈ D, ∀ b, (⟨a,b⟩ₖ : V) ∈ k ↔ DiagonalAt X history a b) {S : V}
    (sub : S ⊆ Y) (constructed : RelativeConstructible (extensionBase Y k) S) : AmbientCollapsed X history S := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  obtain ⟨present,stable,entries⟩ := w.stable_diagonal_extension_base closed clock pairs onto start each oldY oldD fn reads
  let B : Point := ⟨extensionBase Y k,present⟩
  have transitive : IsTransitive B.val := TransitiveClosure.isTransitive_transClosure
  have belongs := TransitiveClass.contains_constructible B transitive (OpenTuring.SetTheory.Classes.ordinal_in_class X) constructed
  exact w.stable_subset_in_limit closed clock pairs onto each carrier sub belongs
    (w.stable_relative_hierarchy closed clock pairs onto start each B transitive stable entries constructed)

end OpenTuring.Theory.I0.Iteration
