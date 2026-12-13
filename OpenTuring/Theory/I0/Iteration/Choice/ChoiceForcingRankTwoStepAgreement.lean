module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterAgreement
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankLevyAgreement

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankGround OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.MembershipEndEmbedding OpenTuring.SetTheory.Graphs Iteration
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (height : Ordinal V) [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual evaluations of smaller names agree on membership and
inclusion in the outer early generic. -/
theorem rank_name_relation_from_outer {Q o one : Points height} (laws : Iteration.OrderLaws Q o one)
    (K : GroundGeneric ((rankInclusion height).toEmbedding Q) (Refines ((rankInclusion height).toEmbedding o)))
    (x y : Points height) :
    let e := rankInclusion height
    let G := e.restrictGeneric K
    let big := e.map_order_laws laws
    letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
    letI := generic_extension_zf big.2.1 K big.1 big.2.2.1 big.2.2.2
    let N := genericNameModel laws.2.1 G laws.1
    let M := genericNameModel big.2.1 K big.1
    (N.val x ∈ N.val y ↔ M.val x.val ∈ M.val y.val) ∧
      (N.val x ⊆ N.val y ↔ M.val x.val ⊆ M.val y.val) := by
  let e := rankInclusion height
  let G := e.restrictGeneric K
  have eq : e.extendGeneric (rankInclusion_subsets height Q) G = K :=
    e.extendGeneric_restrictGeneric (rankInclusion_subsets height Q) K
  have lift := e.extendGeneric_embedding (rankInclusion_subsets height Q) laws G
  dsimp only at lift
  rw [eq] at lift
  obtain ⟨E,values,_⟩ := lift
  let big := e.map_order_laws laws
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  letI := generic_extension_zf big.2.1 K big.1 big.2.2.1 big.2.2.2
  let N := genericNameModel laws.2.1 G laws.1
  let M := genericNameModel big.2.1 K big.1
  change (N.val x ∈ N.val y ↔ M.val x.val ∈ M.val y.val) ∧
    (N.val x ⊆ N.val y ↔ M.val x.val ⊆ M.val y.val)
  have vx : E.toEmbedding (N.val x) = M.val x.val := values x
  have vy : E.toEmbedding (N.val y) = M.val y.val := values y
  rw [← vx,← vy]
  exact ⟨(E.mem_iff _ _).symm,⟨E.map_subset,fun sub z hz =>
    (E.mem_iff _ _).mp (sub _ ((E.mem_iff _ _).mpr hz))⟩⟩

variable [Countable V] [Countable (Points height)]

private theorem rank_forces_mem {Q o one : Points height} (laws : Iteration.OrderLaws Q o one)
    {p : Points height} (hp : p ∈ Q) (x A : Points height) :
    ForcesBelow Q o p (.mem 0 1 : Formula 2) ![x,A] ↔
      ForcesBelow Q.val o.val p.val (.mem 0 1 : Formula 2) ![x.val,A.val] := by
  let e := rankInclusion height
  let big := e.map_order_laws laws
  change ForcesBelow Q o p _ _ ↔ ForcesBelow (e.toEmbedding Q) (e.toEmbedding o) (e.toEmbedding p) _ _
  rw [below_iff_every_generic laws.2.1 laws.1 hp,
    below_iff_every_generic big.2.1 big.1 ((e.mem_iff _ _).mpr hp)]
  constructor
  · intro all K kp
    exact (rank_name_relation_from_outer height laws K x A).1.mp (all (e.restrictGeneric K) ((e.restrictGeneric_holds K p).mpr kp))
  · intro all G gp
    let K := e.extendGeneric (rankInclusion_subsets height Q) G
    have kp := (e.extendGeneric_holds (rankInclusion_subsets height Q) G p.val).mpr ⟨p,gp,rfl⟩
    have eq := e.restrictGeneric_extendGeneric (rankInclusion_subsets height Q) G
    have read := (rank_name_relation_from_outer height laws K x A).1
    change (genericNameModel laws.2.1 (e.restrictGeneric K) laws.1).val x ∈
      (genericNameModel laws.2.1 (e.restrictGeneric K) laws.1).val A ↔ _ at read
    rw [show e.restrictGeneric K = G from eq] at read
    exact read.mpr (all K kp)

omit [Countable V] [Countable (Points height)] in
private theorem rank_union_val (A B : Points height) : (A ∪ B).val = A.val ∪ B.val := by
  let e := rankInclusion height
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff x (A ∪ B)).mp hx
    exact mem_union_iff.mpr ((mem_union_iff.mp ha).imp ((e.mem_iff _ _).mpr) ((e.mem_iff _ _).mpr))
  · intro hx
    rcases mem_union_iff.mp hx with ha | hb
    · obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff x A).mp ha
      exact (e.mem_iff _ _).mpr (mem_union_iff.mpr (.inl ha))
    · obtain ⟨b,hb,rfl⟩ := (e.mem_image_iff x B).mp hb
      exact (e.mem_iff _ _).mpr (mem_union_iff.mpr (.inr hb))

/-- The successor condition and order sets are absolute for the same
bounded name, using the exact correspondence of early generics. -/
theorem rank_successor_agreement {Q o one : Points height} (laws : Iteration.OrderLaws Q o one) (A : Points height) :
    (successorPoset Q o A).val = successorPoset Q.val o.val A.val ∧
      (successorOrder Q o A).val = successorOrder Q.val o.val A.val := by
  let U (z : V) := z ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let e := rankInclusion height
  let big := e.map_order_laws laws
  let tr := OpenTuring.SetTheory.Rank.level_transitive height
  have rawEq : (⋃ˢ domain A).val = ⋃ˢ domain A.val := by
    change e.toEmbedding (⋃ˢ domain A) = _
    rw [e.map_sUnion]
    exact congrArg (fun z : V => ⋃ˢ z) (class_domain_val (P := U) A)
  have entries : (nameEntries Q A).val = nameEntries Q.val A.val := by
    change (⋃ˢ domain A ∪ (domain (⋃ˢ domain A) ×ˢ Q)).val =
      ⋃ˢ domain A.val ∪ (domain (⋃ˢ domain A.val) ×ˢ Q.val)
    have prod : (domain (⋃ˢ domain A) ×ˢ Q).val = (domain (⋃ˢ domain A)).val ×ˢ Q.val :=
      e.map_product (domain (⋃ˢ domain A)) Q
    have dom : (domain (⋃ˢ domain A)).val = domain (⋃ˢ domain A).val :=
      class_domain_val (P := U) (⋃ˢ domain A)
    rw [rank_union_val height,prod,dom,rawEq]
  have sub (x : Points height) :
      x ∈ ℘ (nameEntries Q A) ↔ x.val ∈ ℘ (nameEntries Q.val A.val) := by
    rw [mem_power_iff,mem_power_iff,← entries]
    exact TransitiveClass.subset_iff (P := U) x (nameEntries Q A)
  have smallName {x : V} (hx : x ∈ ℘ (nameEntries Q.val A.val)) : U x :=
    RankGround.subset_small height (nameEntries Q A).property
      (entries.symm ▸ mem_power_iff.mp hx)
  have paired (p x : Points height) :
      (⟨p,x⟩ₖ : Points height) ∈ successorPoset Q o A ↔
        (⟨p.val,x.val⟩ₖ : V) ∈ successorPoset Q.val o.val A.val := by
    rw [successorPoset_reads,successorPoset_reads]
    exact and_congr_right fun hp => (sub x).and (rank_forces_mem height laws hp x A)
  have pos : (successorPoset Q o A).val = successorPoset Q.val o.val A.val := by
    apply mem_ext_iff.mpr
    intro z
    constructor
    · intro hz
      obtain ⟨t,ht,rfl⟩ := (e.mem_image_iff z (successorPoset Q o A)).mp hz
      obtain ⟨p,_,x,_,rfl⟩ := mem_prod_iff.mp (successorPoset_subset Q o A t ht)
      rw [e.map_kpair]
      exact (paired p x).mp ht
    · intro hz
      obtain ⟨p,hp,x,hx,rfl⟩ := mem_prod_iff.mp (successorPoset_subset _ _ _ z hz)
      let p' : Points height := ⟨p,tr.transitive _ Q.property _ hp⟩
      let x' : Points height := ⟨x,smallName hx⟩
      have hit := (e.mem_iff (⟨p',x'⟩ₖ : Points height) (successorPoset Q o A)).mpr ((paired p' x').mpr hz)
      rw [e.map_kpair] at hit
      exact hit
  have ord (p q : Points height) (hp : p ∈ successorPoset Q o A) (hq : q ∈ successorPoset Q o A) :
      Refines (successorOrder Q o A) p q ↔ Refines (successorOrder Q.val o.val A.val) p.val q.val := by
    have hp' : p.val ∈ successorPoset (e.toEmbedding Q) (e.toEmbedding o) A.val :=
      (congrArg (fun X : V => p.val ∈ X) pos).mp hp
    have hq' : q.val ∈ successorPoset (e.toEmbedding Q) (e.toEmbedding o) A.val :=
      (congrArg (fun X : V => q.val ∈ X) pos).mp hq
    change Refines (successorOrder Q o A) p q ↔
      Refines (successorOrder (e.toEmbedding Q) (e.toEmbedding o) A.val) p.val q.val
    apply (successorOrder_reads laws.2.1 laws.1 laws.2.2.1 laws.2.2.2 hp hq).trans
    apply Iff.trans _ (successorOrder_reads big.2.1 big.1 big.2.2.1 big.2.2.2 hp' hq').symm
    have ep : e.toEmbedding (kpair.π₁ p) = kpair.π₁ p.val := e.map_pi1 p
    have eq : e.toEmbedding (kpair.π₁ q) = kpair.π₁ q.val := e.map_pi1 q
    have vp : e.toEmbedding (kpair.π₂ p) = kpair.π₂ p.val := e.map_pi2 p
    have vq : e.toEmbedding (kpair.π₂ q) = kpair.π₂ q.val := e.map_pi2 q
    rw [← ep,← eq,← vp,← vq]
    apply and_congr (e.edge_iff _ _ _).symm
    constructor
    · intro each K kp
      exact (rank_name_relation_from_outer height laws K (kpair.π₂ q) (kpair.π₂ p)).2.mp
        (each (e.restrictGeneric K) ((e.restrictGeneric_holds K (kpair.π₁ p)).mpr kp))
    · intro each G gp
      let K := e.extendGeneric (rankInclusion_subsets height Q) G
      have kp := (e.extendGeneric_holds (rankInclusion_subsets height Q) G _).mpr ⟨kpair.π₁ p,gp,rfl⟩
      have r := (rank_name_relation_from_outer height laws K (kpair.π₂ q) (kpair.π₂ p)).2
      have same : e.restrictGeneric K = G := e.restrictGeneric_extendGeneric (rankInclusion_subsets height Q) G
      rw [same] at r
      exact r.mpr (each K kp)
  refine ⟨pos,mem_ext_iff.mpr fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨t,ht,rfl⟩ := (e.mem_image_iff z (successorOrder Q o A)).mp hz
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod_iff.mp (successorOrder_subset Q o A t ht)
    rw [e.map_kpair]
    exact (ord p q hp hq).mp ht
  · intro hz
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod_iff.mp (successorOrder_subset _ _ _ z hz)
    let p' : Points height := ⟨p,tr.transitive _ (successorPoset Q o A).property _ (pos.symm ▸ hp)⟩
    let q' : Points height := ⟨q,tr.transitive _ (successorPoset Q o A).property _ (pos.symm ▸ hq)⟩
    have hp' : p' ∈ successorPoset Q o A := (congrArg (fun X : V => p ∈ X) pos).mpr hp
    have hq' : q' ∈ successorPoset Q o A := (congrArg (fun X : V => q ∈ X) pos).mpr hq
    exact (e.edge_iff _ p' q').mpr ((ord p' q' hp' hq').mpr hz)

end OpenTuring.SetTheory.Forcing.RankForcing
