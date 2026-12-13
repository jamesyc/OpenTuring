module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGroundCritical
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.DiagonalAgreement

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono cumulativeLevel_defines)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary restrictedGraph at_iff_mem_kpair)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Y k : V} (d : DiagonalGround Y k)
local notation "A" => ConstructiblePoint Y
local notation "B" => ExtendedPoint Y k

private theorem transferred_orbit_supremum {P Q : Type}
    [SetStructure P] [Nonempty P] [P↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    [SetStructure Q] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (e : MembershipEndEmbedding P Q) {j : P → P} {h c s : P} (o : ClassOrbit h c s j)
    (atN : ∀ n : P, znth (e.toEmbedding s) (e.toEmbedding n) = e.toEmbedding (znth s n))
    {code u : Q} (cf : IsFunction code)
    (step : ∀ n ∈ (ω : P), At (fun x y : Q => x ∈ y) code
      (e.toEmbedding (znth s n)) (e.toEmbedding (znth s (succ n))))
    (trace : CriticalOrbit (e.toEmbedding h) (e.toEmbedding c) code u) :
    ⋃ˢ range u = e.toEmbedding h := by
  let f := e.toEmbedding
  have same (n : Q) (hn : n ∈ (ω : Q)) : znth u n = znth (f s) n := by
    apply naturalNumber_induction (fun z : Q => znth u z = znth (f s) z) (by definability) _ _ n hn
    · have zero : f (0 : P) = (0 : Q) := e.map_empty
      rw [trace.starts,← zero,atN,o.first]
    · intro t ht prev
      obtain ⟨n,ni,nt⟩ := (e.mem_image_iff t (ω : P)).mp (e.map_omega.symm ▸ ht)
      have one := (at_iff_mem_kpair _ _ _).mp (trace.follows t ht)
      have two := (at_iff_mem_kpair _ _ _).mp (step n ni)
      have input : znth u t = f (znth s n) := prev.trans ((congrArg (znth (f s)) nt).trans (atN n))
      rw [input] at one
      have found := IsFunction.unique (hf := cf) one two
      exact found.trans ((atN (succ n)).symm.trans (congrArg (znth (f s)) ((e.map_succ n).trans (congrArg succ nt).symm)))
  let seq : Seq u := ⟨IsFunction.of_mem trace.indexed,ω,domain_eq_of_mem_function trace.indexed,inferInstance⟩
  have len := seq.lh_eq_of (domain_eq_of_mem_function trace.indexed)
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro member
    obtain ⟨t,ht,xt⟩ := mem_sUnion_iff.mp member
    exact (e.map_ordinal h o.heightOrdinal).toIsTransitive.transitive _ (range_subset_of_mem_function trace.indexed t ht) _ xt
  · intro xh
    obtain ⟨a,ah,rfl⟩ := (e.mem_image_iff x h).mp xh
    obtain ⟨n,ni,rise⟩ := o.cofinal a ah
    have fn : f n ∈ (ω : Q) := e.map_omega ▸ (e.mem_iff _ _).mpr ni
    have known := (same (f n) fn).trans (atN n)
    exact mem_sUnion_iff.mpr ⟨_,mem_range_of_kpair_mem (seq.znth (len.symm ▸ fn)),known.symm ▸ (e.mem_iff _ _).mpr rise⟩

private theorem package_rank_witness {M : Type}
    [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (γ κ : Ordinal M) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : M}
    (coded : CodedElementary (cumulativeLevel γ.succ.succ.val) code)
    (moved : ∃ a ∈ cumulativeLevel γ.succ.succ.val, ¬At (fun a b : M => a ∈ b) code a a)
    (below : κ < γ) (bad : ¬At (fun a b : M => a ∈ b) code κ.val κ.val)
    (before : ∀ z ∈ κ.val, At (fun a b : M => a ∈ b) code z z)
    (dc : OpenTuring.SetTheory.Choice.PointedDC M)
    (supremum : ∀ v, CriticalOrbit γ.val κ.val code v → ⋃ˢ range v = γ.val) :
    let W := cumulativeLevel γ.val
    let X := cumulativeLevel γ.succ.val
    let g := restrictedGraph code W
    ∃ w : Witness γ.val κ.val W X (derivedMeasure X code g) g,
      ∃ v ∈ X, CriticalOrbit γ.val κ.val code v ∧ ⋃ˢ range v = γ.val ∧
        ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y,
          At (fun a b : M => a ∈ b) code x.val y ↔ y = (w.classMap x).val := by
  let w := proper_witness_at_rank γ κ closed coded moved below bad before dc
  have numbers := subset_trans (RankStatement.embedding_height_infinite γ coded moved) (OpenTuring.SetTheory.Rank.ordinal_subset_level γ)
  obtain ⟨v,inside,trace⟩ := rank_critical_orbit γ κ closed numbers coded below bad before
  have onCarrier := (canonical_collapse_rank γ closed coded moved dc).2.2
  refine ⟨w,v,inside,trace,supremum v trace,fun x hx y => ?_⟩
  exact (onCarrier x.val hx y).symm.trans
    ⟨fun hit => (w.classMap_value x y hit).symm,fun eq => eq.symm ▸ w.classMap_at x⟩

structure DiagonalRankWitness {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (carrier code : M) where
  height : Ordinal M
  critical : Ordinal M
  level : cumulativeLevel height.succ.val = carrier
  closed : OpenTuring.SetTheory.Rank.SuccClosed height
  coded : CodedElementary (cumulativeLevel height.succ.succ.val) code
  moved : ∃ a ∈ cumulativeLevel height.succ.succ.val, ¬At (fun a b : M => a ∈ b) code a a
  proper :
    let W := cumulativeLevel height.val
    let X := cumulativeLevel height.succ.val
    let g := restrictedGraph code W
    ∃ w : Witness height.val critical.val W X (derivedMeasure X code g) g,
      ∃ v ∈ X, CriticalOrbit height.val critical.val code v ∧ ⋃ˢ range v = height.val ∧
        ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y,
          At (fun a b : M => a ∈ b) code x.val y ↔ y = (w.classMap x).val

private theorem package_diagonal_orbit {P Q : Type}
    [SetStructure P] [Nonempty P] [P↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    [SetStructure Q] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (e : MembershipEndEmbedding P Q) {j : P → P} {h c s : P}
    (o : ClassOrbit h c s j) {carrier code : Q}
    (level : cumulativeLevel (e.map_ordinal h o.heightOrdinal).toOrdinal.succ.val = carrier)
    (coded : CodedElementary (cumulativeLevel (e.map_ordinal h o.heightOrdinal).toOrdinal.succ.succ.val) code)
    (cf : IsFunction code)
    (atN : ∀ n : P, znth (e.toEmbedding s) (e.toEmbedding n) = e.toEmbedding (znth s n))
    (reads : ∀ a ∈ h, ∀ y, At (fun a b : Q => a ∈ b) code (e.toEmbedding a) y ↔ y = e.toEmbedding (j a))
    (dc : OpenTuring.SetTheory.Choice.PointedDC Q) :
    Nonempty (DiagonalRankWitness carrier code) := by
  let f := e.toEmbedding
  let γ := (e.map_ordinal h o.heightOrdinal).toOrdinal
  let κ := (e.map_ordinal c o.criticalOrdinal).toOrdinal
  have bad : ¬At (fun x y : Q => x ∈ y) code κ.val κ.val := by
    intro hit
    have eq := e.toEmbedding.injective ((reads c o.below (f c)).mp hit)
    exact mem_irrefl c ((congrArg (fun x : P => c ∈ x) eq).mpr o.rises)
  have before (z : Q) (hz : z ∈ κ.val) : At (fun x y : Q => x ∈ y) code z z := by
    obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff z c).mp hz
    refine (reads a (o.heightOrdinal.toIsTransitive.transitive _ o.below _ ha) (f a)).mpr ?_
    exact congrArg f (o.fixed a (OpenTuring.SetTheory.Rank.ordinal_subset_level o.criticalOrdinal.toOrdinal a ha)).symm
  have closed : OpenTuring.SetTheory.Rank.SuccClosed γ := by
    intro t th
    obtain ⟨a,ah,eq⟩ := (e.mem_image_iff t.val h).mp th
    obtain ⟨n,hn,rise⟩ := o.cofinal a ah
    let ξ := (o.heightOrdinal.of_mem (o.stages n hn)).toOrdinal
    have tξ : succ a ⊆ ξ.val := by
      intro x hx
      rcases mem_succ_iff.mp hx with rfl | xa
      · exact rise
      · exact ξ.ordinal.toIsTransitive.transitive _ rise _ xa
    have inside : succ a ∈ h := lt_of_le_of_lt
      (show (o.heightOrdinal.of_mem ah).toOrdinal.succ ≤ ξ from tξ)
      (show ξ < o.heightOrdinal.toOrdinal from o.stages n hn)
    exact (congrArg (fun z : Q => z ∈ f h) ((congrArg succ eq).trans (e.map_succ a).symm)).mpr ((e.mem_iff _ _).mpr inside)
  have below : κ < γ := (e.mem_iff c h).mpr o.below
  have moved : ∃ a ∈ cumulativeLevel γ.succ.succ.val, ¬At (fun x y : Q => x ∈ y) code a a :=
    ⟨κ.val, OpenTuring.SetTheory.Rank.ordinal_subset_level γ.succ.succ _ (below.trans (γ.lt_succ.trans γ.succ.lt_succ)), bad⟩
  have capture (v : Q) (trace : CriticalOrbit γ.val κ.val code v) : ⋃ˢ range v = γ.val :=
    transferred_orbit_supremum e o atN cf (fun n hn =>
      (reads _ (o.stages n hn) _).mpr (congrArg f (o.shift n hn)).symm) trace
  exact ⟨⟨γ,κ,level,closed,coded,moved,package_rank_witness γ κ closed coded moved below bad before dc capture⟩⟩

set_option maxHeartbeats 800000 in
/-- Recover the proper witness at the very height and critical point
of the normalized diagonal, inside the model that contains its graph. -/

theorem DiagonalGround.proper_witness [A↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [B↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    let code : B := ⟨k,extension_has_parameter Y k⟩
    Nonempty (DiagonalRankWitness (d.inclusion.toEmbedding (basePoint Y)) code) := by
  let e := d.inclusion
  let f := e.toEmbedding
  let C := basePoint Y
  let D := ℘ C
  let code : B := ⟨k,extension_has_parameter Y k⟩
  obtain ⟨j,el,reads,h,c,s,orbit,seq,rank⟩ := d.embedding
  let γ := (e.map_ordinal h orbit.heightOrdinal).toOrdinal
  let X := cumulativeLevel γ.succ.val

  let η := ((TransitiveClass.ordinal_iff h).mp orbit.heightOrdinal).toOrdinal
  have sameOrdinal : (⟨η.succ,OpenTuring.SetTheory.Classes.ordinal_in_class Y η.succ⟩ : A) = succ h := Subtype.ext (TransitiveClass.succ_val h).symm
  have agreement (z : V) (hz : z ⊆ Y) :=
    Iff.intro (extension_contains_class d.transitive k) (d.subsets z hz)
  have yrank : (cumulativeLevel (⟨η.succ,OpenTuring.SetTheory.Classes.ordinal_in_class Y η.succ⟩ : A)).val = Y :=
    sameOrdinal.symm ▸ congrArg (fun x : A => x.val) rank.symm
  have sameNew : γ.succ.val = (⟨η.succ,OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase Y k) η.succ⟩ : B) := Subtype.ext (TransitiveClass.succ_val (f h))
  have level : cumulativeLevel γ.succ.val = f C := by
    rw [sameNew]
    exact Subtype.ext (relative_rank_agreement (OpenTuring.SetTheory.Classes.ordinal_in_class Y) (OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase Y k)) η.succ Y yrank agreement)
  have low : cumulativeLevel h ⊆ C := by
    rw [show C = cumulativeLevel (succ h) from rank]
    exact cumulativeLevel_mono (le_of_lt orbit.heightOrdinal.toOrdinal.lt_succ)
  have belowPow (a : A) (ha : a ∈ h) : a ∈ D := by
    have inC := low a (OpenTuring.SetTheory.Rank.ordinal_subset_level orbit.heightOrdinal.toOrdinal a ha)
    exact mem_power_iff.mpr (((TransitiveClass.transitive_iff C).mpr d.transitive).transitive a inC)
  have acts (a : A) (ha : a ∈ D) (y : V) : At (fun x y : V => x ∈ y) k a.val y ↔ y = (j a).val := by
    letI := IsFunction.of_mem d.graph
    have known := reads a ha
    refine ⟨fun hit => IsFunction.unique ((at_iff_mem_kpair _ _ _).mp hit) ((at_iff_mem_kpair _ _ _).mp known),?_⟩
    rintro rfl
    exact known
  have fixedC : j C = C := by
    have sh : j (succ h) = succ h := (SetTheoryMap.preservesFunction el succ.defined ![h]).trans (congrArg succ orbit.fixedHeight)
    have lev : j (cumulativeLevel (succ h)) = cumulativeLevel (j (succ h)) :=
      SetTheoryMap.preservesFunction el cumulativeLevel_defines ![succ h]
    exact (congrArg j rank).trans (lev.trans ((congrArg cumulativeLevel sh).trans rank.symm))
  have fixedD : j D = D := (SetTheoryMap.preservesFunction el power.defined ![C]).trans (congrArg (fun t : A => ℘ t) fixedC)
  have naturals := RankGround.omega_below_critical el orbit.criticalOrdinal.toOrdinal orbit.rises orbit.fixed
  have raw := coded_elementary_of_class_restriction el (fun n hn => orbit.fixed n
    (OpenTuring.SetTheory.Rank.ordinal_subset_level orbit.criticalOrdinal.toOrdinal n (orbit.criticalOrdinal.toIsTransitive.transitive _ naturals _ hn))) fixedD d.graph acts
  have samePow : D.val = (℘ (f C)).val := (extension_power_agreement Y k).mpr agreement
  have coded : CodedElementary (cumulativeLevel γ.succ.succ.val) code := by
    rw [OpenTuring.SetTheory.Rank.level_succ γ.succ,level]
    exact class_codedElementary_of_ambient (samePow ▸ raw)
  have dc := OpenTuring.SetTheory.Choice.models_iff_pointed.mp (d.model.models_set
    (show OpenTuring.SetTheory.Choice.pointedSentence ∈ OpenTuring.SetTheory.Rank.rankChoiceTheory from .inr (.inl rfl)))
  have cf := (class_function_iff code (℘ (f C)) (℘ (f C))).mpr (samePow ▸ d.graph)
  have atN (n : A) : znth (f s) (f n) = f (znth s n) := by
    apply Subtype.ext
    simp only [class_znth_val, f, e, d.inclusion_value]
  have liftReads (a : A) (ha : a ∈ h) (y : B) :
      At (fun x y : B => x ∈ y) code (f a) y ↔ y = f (j a) := by
    have projection (x : A) : (f x).val = x.val := d.inclusion_value x
    have read := class_at_iff code (f a) y
    rw [projection a] at read
    exact read.trans ((acts a (belowPow a ha) y.val).trans
      ⟨fun eq => Subtype.ext (eq.trans (projection (j a)).symm),
        fun eq => (congrArg Subtype.val eq).trans (projection (j a))⟩)
  exact package_diagonal_orbit e orbit level coded (IsFunction.of_mem cf) atN liftReads dc

end OpenTuring.SetTheory.Forcing
