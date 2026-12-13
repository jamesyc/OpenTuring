module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.InverseReflection.PolicyTransfer

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)

open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs OpenTuring.Theory.I0.Iteration
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [TransitiveClass.ContainsOmega P]
variable [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Pt" => Subtype P

/-- One reserve stage pays for one square root. All conclusions are
ambient set facts about the new factor on the smaller stage, including
the countably many prescribed arguments and the backward parameter.
This step uses elementarity of the old factor only on the larger stage. -/
theorem refine_at_reserve {S graph : V} (state : ∀ x, P x ↔ x ∈ S) (j : Pt → Pt) (elem : Elementary (· ∈ ·) j)
    (w c height orbit lock d q κ β tests B : Pt)
    (old : CriticalFactor S κ.val graph) (action : FactorAction (value graph) w.val c.val height.val orbit.val lock.val κ.val)
    (computes : ∀ x : Pt, (j x).val = value graph x.val)
    (dFixed : j d = d) (lockFixed : j lock = lock) (wRank : w.val = cumulativeLevel height.val) (power : c.val = ℘ w.val)
    (heightOrd : IsOrdinal height.val) (closed : OpenTuring.SetTheory.Rank.SuccClosed heightOrd.toOrdinal)
    (critBelow : κ.val ∈ height.val) (sDomain : ∀ n ∈ (ω : V), znth orbit.val n ∈ height.val)
    (nat : ∀ i ∈ (ω : Pt), j i = i) (chart : q ∈ d ^ (℘ w)) (onto : range q = d)
    (trD : IsTransitive d.val) (wIn : w ∈ d) (cIn : c ∈ d) (heightIn : height ∈ d) (lockIn : lock.val ⊆ d.val)
    (below : β ∈ κ) (testsIn : tests ∈ d) (seq : Seq tests) (bIn : B ∈ d) :
    ∃ crit ∈ κ.val, ∃ k, β.val ∈ crit ∧ CriticalFactor d.val crit k ∧ value k crit = κ.val ∧
      value k (k ↾ w.val) = graph ↾ w.val ∧ FactorAction (value k) w.val c.val height.val orbit.val lock.val crit ∧
      (∃ pre ∈ d.val, value k pre = B.val) ∧ ∀ i ∈ (ω : V), i ∈ lh tests.val → value k (znth tests.val i) = value graph (znth tests.val i) := by
  let H := heightOrd.toOrdinal
  have geom := reserve_rank_geometry H w c wRank power
  have rank (t : Pt) (ht : t ∈ height) : (cumulativeLevel t).val = cumulativeLevel t.val ∧ cumulativeLevel t ∈ d := by
    let u := (heightOrd.of_mem (show t.val ∈ height.val from ht)).toOrdinal
    obtain ⟨name,eq,_,level⟩ := geom.2 u (le_of_lt (show u < H from ht))
    have same : name = t := Subtype.ext eq
    subst name
    have rankIn : cumulativeLevel t.val ∈ w.val := by
      rw [wRank]
      exact (OpenTuring.SetTheory.Rank.mem_cumulativeLevel H).mpr ⟨u.val,ht,subset_refl _⟩
    exact ⟨level,trD.transitive w.val wIn _ (level.symm ▸ rankIn)⟩
  have pairs (a : V) (ha : a ∈ w.val) (b : V) (hb : b ∈ w.val) : (⟨a,b⟩ₖ : V) ∈ w.val := by
    rw [wRank] at ha hb ⊢
    exact pair_at_limit H closed ha hb
  have localAction := action_in_reserve elem computes w c height orbit lock κ action
  obtain ⟨lower,lowerEq,fn,lowerC,reads⟩ := internal_lower_graph state j elem old.2.1 (fun x => (computes x).symm) w c localAction.1 power pairs
  have wd : w ⊆ d := fun x hx => trD.transitive w.val wIn x.val hx
  have cd : c ⊆ d := fun x hx => trD.transitive c.val cIn x.val hx
  have subsets (v : Pt) (hv : v ∈ w) (u : Pt) (uv : u ⊆ v) : u ∈ w := by
    have b := (OpenTuring.SetTheory.Rank.mem_cumulativeLevel H).mp (show v.val ∈ cumulativeLevel H.val from wRank ▸ (show v.val ∈ w.val from hv))
    obtain ⟨t,ht,vs⟩ := b
    change u.val ∈ w.val
    rw [wRank]
    exact (OpenTuring.SetTheory.Rank.mem_cumulativeLevel H).mpr ⟨t,ht,subset_trans ((TransitiveClass.subset_iff u v).mp uv) vs⟩
  have critD : κ ∈ d := trD.transitive height.val heightIn κ.val critBelow
  have jump : κ ∈ j κ := by
    change κ.val ∈ (j κ).val
    rw [computes κ]
    exact (action.2.2.2.2.2.2.1 κ.val critBelow).2.2.1 (subset_refl _)
  have prior (u : Pt) (hu : u ∈ κ) : u ∈ d ∧ j u = u := ⟨trD.transitive κ.val critD u.val hu,
    Subtype.ext ((computes u).trans (old.2.2.2.2.1 u.val hu))⟩
  have ordinal := (TransitiveClass.ordinal_iff κ).mpr old.1
  have rankIn := (TransitiveClass.transitive_iff d).mpr trD
  have timeIn (i : Pt) (hi : i ∈ (ω : Pt)) : znth orbit i ∈ d := by
    have hi' : i.val ∈ (ω : V) := TransitiveClass.omega_val (TransitiveClass.ContainsOmega.omega_mem (P := P)) ▸
      (show i.val ∈ (ω : Pt).val from hi)
    change (znth orbit i).val ∈ d.val
    rw [class_znth_val]
    exact trD.transitive height.val heightIn _ (sDomain i.val hi')
  obtain ⟨v,vκ,k,bv,factor,rise,square,kLow,policy,⟨pre,preD,preimage⟩,agree⟩ :=
    root_with_policy elem dFixed localAction lockFixed fn reads subsets chart onto wd (cd lower lowerC) nat ordinal
      (rankIn.transitive (cumulativeLevel κ) (rank κ critBelow).2) critD jump prior below testsIn seq bIn rankIn wIn cIn heightIn
      ((TransitiveClass.subset_iff lock d).mpr lockIn) (fun t ht => (rank t ht).2) timeIn
  have fnK := (class_function_iff k d d).mp factor.2.1
  letI := IsFunction.of_mem fnK
  have atValue (x : Pt) (hx : x ∈ d) : value k.val x.val = (value k x).val :=
    value_of_entry ((class_entry_iff k x _).mp (function_value_entry factor.2.1 hx))
  have vIn := trD.transitive κ.val critD v.val vκ
  have vHeight := heightOrd.toIsTransitive.transitive κ.val critBelow v.val vκ
  have lowEq := class_restrict_val factor.2.1 w
  refine ⟨v.val,vκ,k.val,bv,critical_factor_from_reserve factor vIn trD (rank v vHeight).1 (trD.transitive _ (rank v vHeight).2),
    (atValue v vIn).trans (congrArg Subtype.val rise),?_,?_,⟨pre.val,preD,(atValue pre preD).trans (congrArg Subtype.val preimage)⟩,?_⟩
  · rw [← lowEq,atValue _ kLow,congrArg Subtype.val square,lowerEq]
  · exact action_from_reserve factor.2.1 policy trD wIn cIn heightIn lockIn rank (fun i hi => trD.transitive height.val heightIn _ (sDomain i hi))
  · intro i hi slot
    have len : i ∈ (lh tests).val := (class_lh_val tests).symm ▸ slot
    let t : Pt := ⟨i,TransitiveClass.mem (lh tests).property len⟩
    have time : t ∈ (ω : Pt) := (congrArg (fun u => i ∈ u)
      (TransitiveClass.omega_val (TransitiveClass.ContainsOmega.omega_mem (P := P)))).mpr hi
    have inside : znth tests t ∈ d := by
      have pair := trD.transitive tests.val testsIn _ ((class_entry_iff tests t (znth tests t)).mp (seq.znth len))
      exact (pair_components_in trD pair).2
    have named : (znth tests t).val = znth tests.val i := class_znth_val tests t
    rw [← named,atValue _ inside,congrArg Subtype.val (agree t time len),computes]

end OpenTuring.Theory.I0.Iteration.InverseReflection
