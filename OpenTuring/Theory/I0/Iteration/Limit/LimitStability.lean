module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.DiagonalDefinitions

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
@[expose] def EventuallyFixed (X history a : V) : Prop :=
  EventuallyOnOmega fun i => MapAt X (kpair.π₁ (znth history i)) a a

def eventuallyFixedDef : SetTheorySemisentence 3 :=
  “X h a. ∃ N, !isω N ∧ ∃ n ∈ N, ∀ i ∈ N, !isSubsetOf n i → ∃ p U, !znth.dfn p h i ∧ !kpair.π₁.dfn U p ∧
    !OpenTuring.Theory.I0.ultrapowerEmbeddingDef X U a a”

theorem eventuallyFixed_defines : ℒₛₑₜ-relation₃[V] EventuallyFixed via eventuallyFixedDef :=
  .mk fun v => by simp [eventuallyFixedDef,EventuallyFixed,EventuallyOnOmega,MapAt,ω.defined.iff,Subset.defined_isSubsetOf.iff,
    znth.defined.iff,kpair.π₁.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (start : znth history 0 = (⟨U,graph⟩ₖ : V))
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto start each

set_option maxHeartbeats 700000 in
/-- Every element of the first limit is eventually fixed in the original
model. A fixed hull defines its value uniformly from each later seed. -/
theorem Witness.first_limit_point_stable {v : V} (inside : AmbientCollapsed X history v) : EventuallyFixed X history v := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let states := fun k hk => (each k hk).1
  obtain ⟨y,eq,model⟩ := (w.inner_limit_model_iff closed clock pairs onto each start v).mp inside
  subst v
  obtain ⟨p,atY⟩ := inside
  obtain ⟨shape,time,present⟩ := atY.node.1
  let n := kpair.π₁ p
  let init : Point := ⟨_,present⟩
  have initial := (congrArg (fun q : V => AmbientLimitAt X history q p) shape).mp
    (w.ambient_limit_reads_self closed clock pairs onto states atY.node)
  obtain ⟨β,s,fa,seq,finite,ord,fs,hit⟩ := w.fixed_ordinal_hulls_cover closed clock pairs onto states init
  let a : Point := ⟨β,OpenTuring.SetTheory.Classes.ordinal_in_class X β⟩
  let H := definableHull (insert s (insert C C)) (relativeConstructibleStage C a)
  have nNat : n ∈ (ω : Point).val := ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)).symm ▸ time
  let nt : Point := ⟨n,class_mem (ω : Point).property nNat⟩
  obtain ⟨maps,diagram,system,reads⟩ := w.constructible_fixed_hull_diagram closed start each a s fa.2 fs
  obtain ⟨f,run⟩ := carrierRun_exists (maps := maps) (start := nt) (X := H) hit system.function
  let raw := run.ambient_of_tail (fun k hk _ => system.function k hk)
  have nodes (k : V) (hk : k ∈ (ω : V)) : RelativeConstructible X (znth f.val k) := class_mem H.property (raw.value_mem hk)
  let valueAt (k : V) (hk : k ∈ (ω : V)) : Point := ⟨_,nodes k hk⟩
  have restriction (k : V) (hk : k ∈ (ω : V)) :
      Restricts X (kpair.π₁ (znth history k)) H.val H.val (znth maps.val k) := by
    have nat : k ∈ (ω : Point).val := ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)).symm ▸ hk
    let i : Point := ⟨k,class_mem (ω : Point).property nat⟩
    have r := ((states k hk).2.choose_spec).restriction_of_inner_reads H (znth maps i) (system.function i nat) (reads i nat)
    simpa only [class_znth_val] using r
  have step (k : V) (hk : k ∈ (ω : V)) (after : n ⊆ k) :
      MapAt X (kpair.π₁ (znth history k)) (znth f.val k) (znth f.val (SetTheory.succ k)) := by
    let r := restriction k hk
    letI := IsFunction.of_mem r.1
    obtain ⟨z,_,edge⟩ := exists_of_mem_function r.1 (znth f.val k) (raw.value_mem hk)
    rw [raw.after k hk after,OpenTuring.SetTheory.Graphs.value_of_entry edge]
    exact (r.map_iff (raw.value_mem hk)).mpr edge
  have atStart : LimitValueAt X history n (znth f.val n) y.val := by rw [raw.at_start time]; exact ⟨p,initial,atY⟩
  have defRead : ℒₛₑₜ-function₁[V] (znth f.val) :=
    DefinableFunction₂.comp (F := znth) (DefinableFunction.const f.val) (DefinableFunction.projection 0)
  have along := w.limit_value_along closed clock pairs onto each time (znth f.val) defRead
    (fun k hk _ => nodes k hk) step atStart
  let seed (k : V) (hk : k ∈ (ω : V)) : Point := ⟨_,((states k hk).2.choose_spec).proper⟩
  have evalAt (k : V) (hk : k ∈ (ω : V)) (out : Point) :=
    w.hull_limit_value_at_time closed clock pairs onto each hk a s (valueAt k hk) out fa ⟨seq,finite,ord⟩ fs
      (show valueAt k hk ∈ H from raw.value_mem hk)
  refine ⟨n,time,fun k hk after => ?_⟩
  let j := (states k hk).2.choose_spec
  let next := SetTheory.succ k
  have hn := ω_succ_closed hk
  have after' : n ⊆ next := fun z hz => mem_succ_iff.mpr (.inr (after z hz))
  have moved := (SetTheoryMap.relation j.classMap_elementary hullLimitValue_defines
    ![C,seed k hk,a,s,0,valueAt k hk,y]).mp ((evalAt k hk y).mpr (along k hk after))
  change HullLimitValue (j.classMap C) (j.classMap (seed k hk)) (j.classMap a) (j.classMap s)
    (j.classMap 0) (j.classMap (valueAt k hk)) (j.classMap y) at moved
  have seedNext : j.classMap (seed k hk) = seed next hn := Subtype.ext (j.classMap_value _ _ (each k hk).2.2.1)
  have valueNext : j.classMap (valueAt k hk) = valueAt next hn := Subtype.ext (j.classMap_value _ _ (step k hk after))
  rw [j.classMap_carrier,seedNext,show j.classMap a = a from Subtype.ext (j.classMap_value _ _ (fa.2 k hk)),
    show j.classMap s = s from Subtype.ext (j.classMap_value _ _ (fs k hk)),j.classMap_fixes_naturals _ zero_mem_ω,valueNext] at moved
  obtain ⟨l,graph,_⟩ := w.first_limit_elementary closed clock pairs onto each hn
  have same := ((graph (valueAt next hn) _).mp ((evalAt next hn (j.classMap y)).mp moved)).trans
    ((graph (valueAt next hn) _).mp (along next hn after')).symm
  exact same ▸ j.classMap_at y

end OpenTuring.Theory.I0.Iteration
