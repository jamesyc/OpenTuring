module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankPowers
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Capture
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Sequence
public import OpenTuring.Theory.I0.Iteration.Rank.StageRestriction

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary at_iff_mem_kpair codedElementary_defines)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem prefix_inter {S maps : V} (sys : CarrierSystem S maps)
    (step : ∀ n ∈ (ω : V), ∀ a ∈ S, ∀ b ∈ S, a ∩ b ∈ S →
      value (znth maps n) (a ∩ b) = value (znth maps n) a ∩ value (znth maps n) b) :
    ∀ n ∈ (ω : V), ∀ a ∈ S, ∀ b ∈ S, a ∩ b ∈ S →
      value (inversePrefix S maps n) (a ∩ b) = value (inversePrefix S maps n) a ∩ value (inversePrefix S maps n) b := by
  let test (g : V) := ∀ a ∈ S, ∀ b ∈ S, a ∩ b ∈ S → value g (a ∩ b) = value g a ∩ value g b
  have defTest : ℒₛₑₜ-predicate[V] test := by unfold test; definability
  have defP := DefinablePred.comp (P := test) (inversePrefix_definable S maps)
  apply naturalNumber_induction (fun n => test (inversePrefix S maps n)) defP
  · intro a ha b hb hab
    have idAt {x : V} (hx : x ∈ S) : value (SetTheory.identity S) x = x := value_of_entry (kpair_mem_identity_iff.mpr ⟨hx,rfl⟩)
    rw [inversePrefix_zero,idAt hab,idAt ha,idAt hb]
  · intro n hn ih a ha b hb hab
    have img {x : V} (hx : x ∈ S) := (mem_of_mem_functions (sys.function n hn) (function_value_entry (sys.function n hn) hx)).2
    have eq := step n hn a ha b hb hab
    rw [prefix_apply sys hn hab,prefix_apply sys hn ha,prefix_apply sys hn hb,eq]
    exact ih _ (img ha) _ (img hb) (eq ▸ img hab)

/-- The stabilized graph preserves intersection of lower-rank sets
by reading the three involved values at a common internal time. -/
theorem inverse_inter {D S W J maps : V} (sub : D ⊆ S) (sys : CarrierSystem S maps) (fn : J ∈ W ^ D)
    (reads : ∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue S maps x y)
    (step : ∀ n ∈ (ω : V), ∀ a ∈ S, ∀ b ∈ S, a ∩ b ∈ S →
      value (znth maps n) (a ∩ b) = value (znth maps n) a ∩ value (znth maps n) b)
    {a b : V} (ha : a ∈ D) (hb : b ∈ D) (hab : a ∩ b ∈ D) :
    value J (a ∩ b) = value J a ∩ value J b := by
  obtain ⟨i,hi,atI⟩ := (reads a ha _).mp (function_value_entry fn ha)
  obtain ⟨j,hj,atJ⟩ := (reads b hb _).mp (function_value_entry fn hb)
  obtain ⟨k,hk,atK⟩ := (reads (a ∩ b) hab _).mp (function_value_entry fn hab)
  obtain ⟨l,hl,il,jl⟩ := common_time hi hj
  obtain ⟨m,hm,lm,km⟩ := common_time hl hk
  rw [← atI m hm (subset_trans il lm),← atJ m hm (subset_trans jl lm),← atK m hm km]
  exact prefix_inter sys step m hm a (sub _ ha) b (sub _ hb) (sub _ hab)

private theorem factor_inter {S k : V} (tr : IsTransitive S) (fn : k ∈ S ^ S) (coded : CodedElementary S k)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ∩ b ∈ S) :
    value k (a ∩ b) = value k a ∩ value k b := by
  let E := fun x y : V => x ∈ y
  let x : Domain E S := ⟨a,ha⟩
  let y : Domain E S := ⟨b,hb⟩
  let z : Domain E S := ⟨a ∩ b,hab⟩
  obtain ⟨f,graph,elementary⟩ := coded.decoded_elementary
  have val (u : Domain E S) := (graph.at_iff u _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn u.property))
  have law := RelativeSetOperations.preserves_inter tr elementary (out := z) (A := x) (B := y) rfl
  rw [val z,val x,val y] at law
  exact law

/-- Restrict a reserve factor to a fixed carrier. Only its action on
the carrier is used by an inverse system, allowing the reserve to vary
with the row. -/
theorem fixed_carrier_factor {S C k : V} (tr : IsTransitive S) (cS : C ∈ S)
    (fn : k ∈ S ^ S) (coded : CodedElementary S k) (fixed : value k C = C) :
    let f := k ↾ C
    f ∈ C ^ C ∧ (∀ a ∈ C, value f a = value k a) ∧
      (∀ a ∈ C, ∀ b ∈ C, (a = b ↔ value f a = value f b) ∧ (a ∈ b ↔ value f a ∈ value f b)) ∧
      (∀ a ∈ C, ∀ b ∈ C, a ⊆ b ↔ value f a ⊆ value f b) ∧
      ∀ a ∈ C, ∀ b ∈ C, a ∩ b ∈ C → value f (a ∩ b) = value f a ∩ value f b := by
  let f := k ↾ C
  have inside := tr.transitive C cS
  have cmp := factor_comparisons fn coded
  have target (a : V) (ha : a ∈ C) : value k a ∈ C :=
    fixed ▸ (cmp a (inside a ha) C cS).2.mp ha
  letI := IsFunction.of_mem fn
  have restrictFn : f ∈ C ^ C := by
    apply mem_function.intro
    · intro p hp
      obtain ⟨edge,x,hx,y,rfl⟩ := mem_restrict_iff.mp hp
      exact mem_prod_iff.mpr ⟨x,hx,y,value_of_entry edge ▸ target x hx,rfl⟩
    · intro x hx
      obtain ⟨y,edge,unique⟩ := exists_unique_of_mem_function fn x (inside x hx)
      exact ⟨y,kpair_mem_restrict_iff.mpr ⟨edge,hx⟩,fun z e => unique z (kpair_mem_restrict_iff.mp e).1⟩
  letI := IsFunction.of_mem restrictFn
  have val (a : V) (ha : a ∈ C) : value f a = value k a :=
    value_of_entry (kpair_mem_restrict_iff.mpr ⟨function_value_entry fn (inside a ha),ha⟩)
  refine ⟨restrictFn,val,fun a ha b hb => ?_,fun a ha b hb => ?_,fun a ha b hb hab => ?_⟩
  · rw [val a ha,val b hb]
    exact cmp a (inside a ha) b (inside b hb)
  · rw [val a ha,val b hb]
    exact factor_subset tr fn coded (inside a ha) (inside b hb)
  · rw [val a ha,val b hb,val (a ∩ b) hab]
    exact factor_inter tr fn coded (inside a ha) (inside b hb) (inside _ hab)

/-- The same restriction preserves the reserve's internally coded
truth about any fixed transitive member. -/
theorem fixed_carrier_coded {S C k : V} (tr : IsTransitive S) (tc : IsTransitive C)
    (cS : C ∈ S) (fn : k ∈ S ^ S) (coded : CodedElementary S k) (fixed : value k C = C) :
    CodedElementary C (k ↾ C) := by
  have restr := (fixed_carrier_factor tr cS fn coded fixed).1
  have atC := (at_iff_mem_kpair _ _ _).mpr (fixed ▸ function_value_entry fn cS)
  have sub := tr.transitive C cS
  exact common_restriction coded.2 tc cS cS sub sub atC (plain_assignment restr)
    (fun x y e => (at_iff_mem_kpair _ _ _).mpr (kpair_mem_restrict_iff.mp ((at_iff_mem_kpair _ _ _).mp e)).1)

/-- Elementarity of a prefix is proved by internal natural induction,
including prefixes of nonstandard length. -/
theorem prefix_coded {S maps : V} (sys : CarrierSystem S maps)
    (factors : ∀ n ∈ (ω : V), CodedElementary S (znth maps n)) :
    ∀ n ∈ (ω : V), CodedElementary S (inversePrefix S maps n) := by
  have := inversePrefix_definable S maps
  have := (codedElementary_defines (V := V)).to_definable
  apply naturalNumber_induction (fun n => CodedElementary S (inversePrefix S maps n)) (by definability)
  · rw [inversePrefix_zero]
    exact ⟨plain_assignment (identity_mem_function S),identity_preserves S⟩
  · intro n hn ih
    rw [inversePrefix_succ S maps hn]
    exact ⟨plain_assignment (compose_function (sys.function n hn) (prefix_function sys n hn)),
      compose_rank_elementary (sys.function n hn) (factors n hn).2 ih.2⟩

/-- A compatible sequence of preimages gives a single preimage under the
lift. Only the one-step equalities on that sequence are required. -/
theorem capture_backward_sequence {D W S J maps cuts past B : V} (trD : IsTransitive D)
    (sub : D ⊆ W) (large : W ⊆ S) (sys : CarrierSystem S maps)
    (stepSub : ∀ n ∈ (ω : V), ∀ a ∈ S, ∀ b ∈ S, a ⊆ b ↔ value (znth maps n) a ⊆ value (znth maps n) b)
    (stepInter : ∀ n ∈ (ω : V), ∀ a ∈ S, ∀ b ∈ S, a ∩ b ∈ S →
      value (znth maps n) (a ∩ b) = value (znth maps n) a ∩ value (znth maps n) b)
    (fn : J ∈ W ^ D) (reads : ∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue S maps x y)
    (bounded : B ⊆ W) (start : znth past 0 = B) (nodes : ∀ n ∈ (ω : V), znth past n ∈ S)
    (back : ∀ n ∈ (ω : V), value (znth maps n) (znth past (SetTheory.succ n)) = znth past n)
    (inside : ∀ n ∈ (ω : V), znth cuts n ∈ D)
    (small : ∀ x ∈ D, ∃ n ∈ (ω : V), x ⊆ znth cuts n)
    (boundedSets : ∀ n ∈ (ω : V), ∀ a ⊆ znth cuts n, a ∈ D)
    (fixSets : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ⊆ m →
      ∀ a ⊆ znth cuts n, value (znth maps m) a = a)
    (transitiveCuts : ∀ n ∈ (ω : V), IsTransitive (znth cuts n))
    (cover : ∀ y ∈ B, ∃ n ∈ (ω : V), y ∈ value J (znth cuts n)) :
    ∃ A ∈ ℘ D, carrierLift W J A = B := by
  have DS := subset_trans sub large
  have forward : ∀ n ∈ (ω : V), value (inversePrefix S maps n) (znth past n) = B := by
    have := inversePrefix_definable S maps
    apply naturalNumber_induction (fun n => value (inversePrefix S maps n) (znth past n) = B) (by definability)
    · rw [inversePrefix_zero,← start]
      exact value_of_entry (kpair_mem_identity_iff.mpr ⟨nodes 0 zero_mem_ω,rfl⟩)
    · intro n hn ih
      rw [prefix_apply sys hn (nodes _ (ω_succ_closed hn)),back n hn]
      exact ih
  have sliceBound (n : V) : znth past n ∩ znth cuts n ⊆ znth cuts n := fun _ hx => (mem_inter_iff.mp hx).2
  have agrees {i x : V} (hi : i ∈ (ω : V)) (le : x ⊆ znth cuts i) : value J x = value (inversePrefix S maps i) x := by
    have hx := boundedSets i hi x le
    exact inverseValue_unique ((reads x hx _).mp (function_value_entry fn hx))
      (inverseValue_at sys hi (DS _ hx) fun m hm im => fixSets i hi m hm im x le)
  refine lift_captures_target trD sub fn bounded (fun x hx y hy => (inverse_test DS sys
    (mem_function_of_mem_function_of_subset fn large) reads (Subset.defined_isSubsetOf (V := V)).to_definable
    stepSub hx hy).mp) inside small
    (fun i hi => boundedSets i hi _ (sliceBound i)) ?_ cover ?_
  · intro i hi
    apply naturalNumber_induction (fun m => i ⊆ m → znth past i ∩ znth cuts i = znth past m ∩ znth cuts i) (by definability)
    · intro early
      rw [show i = 0 from subset_empty_iff_eq_empty.mp early]
    · intro m hm ih le
      rcases natural_below_successor hi hm le with eq | im
      · rw [eq]
      rw [ih im]
      apply mem_ext_iff.mpr
      intro x
      rw [mem_inter_iff,mem_inter_iff]
      apply and_congr_left
      intro xc
      have hx := DS x (trD.transitive _ (inside i hi) x xc)
      have fixed := fixSets i hi m hm im x ((transitiveCuts i hi).transitive x xc)
      have cmp := (sys.compares m hm x hx _ (nodes _ (ω_succ_closed hm))).2
      rw [fixed,back m hm] at cmp
      exact cmp.symm
  · intro n hn
    rw [agrees hn (sliceBound n),agrees hn (subset_refl _),← forward n hn]
    exact prefix_inter sys stepInter n hn
      _ (nodes n hn) _ (DS _ (inside n hn)) (DS _ (boundedSets n hn _ (sliceBound n)))

/-- To preserve a chosen subset during refinement it suffices that all
the bounded images specifying that subset agree on a cofinal family of cuts. -/
theorem lift_eq_of_cut_agreement {D W J K A cuts : V} (sub : D ⊆ W) (jFn : J ∈ W ^ D) (kFn : K ∈ W ^ D)
    (jMono : ∀ x ∈ D, ∀ y ∈ D, x ⊆ y → value J x ⊆ value J y)
    (kMono : ∀ x ∈ D, ∀ y ∈ D, x ⊆ y → value K x ⊆ value K y)
    (inside : ∀ n ∈ (ω : V), znth cuts n ∈ D) (slices : ∀ n ∈ (ω : V), A ∩ znth cuts n ∈ D)
    (small : ∀ x ∈ D, ∃ n ∈ (ω : V), x ⊆ znth cuts n)
    (agrees : ∀ n ∈ (ω : V), value J (A ∩ znth cuts n) = value K (A ∩ znth cuts n)) :
    carrierLift W J A = carrierLift W K A := by
  have reads {g : V} (fn : g ∈ W ^ D) (mono : ∀ x ∈ D, ∀ y ∈ D, x ⊆ y → value g x ⊆ value g y) (y : V) :
      y ∈ carrierLift W g A ↔ y ∈ W ∧ ∃ n ∈ (ω : V), y ∈ value g (A ∩ znth cuts n) := by
    letI := IsFunction.of_mem fn
    rw [lift_reads]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨d,_,z,e,yz⟩
      have hx := (mem_of_mem_functions fn e).1
      obtain ⟨n,hn,bound⟩ := small _ hx
      exact ⟨n,hn,mono _ hx _ (slices n hn) (fun x hx => mem_inter_iff.mpr ⟨(mem_inter_iff.mp hx).1,bound x hx⟩)
        y ((value_of_entry e).symm ▸ yz)⟩
    · rintro ⟨n,hn,hit⟩
      exact ⟨_,sub _ (inside n hn),_,function_value_entry fn (slices n hn),hit⟩
  apply mem_ext_iff.mpr
  intro y
  rw [reads jFn jMono,reads kFn kMono]
  exact and_congr_right fun _ => exists_congr fun n => and_congr_right fun hn => by rw [agrees n hn]

end OpenTuring.Theory.I0.Iteration.InverseReflection
