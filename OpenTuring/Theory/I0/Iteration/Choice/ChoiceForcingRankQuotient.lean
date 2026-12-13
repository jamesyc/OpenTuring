module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingGlobalRankLift
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGenericEmbedding

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.MembershipEndEmbedding
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The quotient formed inside a transitive ground rank is exactly the
corresponding full rank of the outer quotient. This identification
commutes with the checks of all parameters of the smaller model. -/
theorem rank_quotient_equiv_with_values (height : Ordinal V) [Nonempty (RankGround.Points height)]
    [(RankGround.Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {Q o one : RankGround.Points height}
    (laws : Iteration.OrderLaws Q o one) (G : GroundGeneric Q (Refines o))
    (supply : ∀ b ∈ height.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < height ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q.val ∈ cumulativeLevel μ.val) :
    let inc := rankInclusion height
    let big := inc.map_order_laws laws
    let H := inc.extendGeneric (rankInclusion_subsets height Q) G
    letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
    let c := checkEmbedding big.2.1 H big.1 big.2.2.1 big.2.2.2
    let h := (c.map_ordinal height.val height.ordinal).toOrdinal
    ∃ E : GenericExtension laws.2.1 G laws.1 ≃ RankGround.Points h,
      (∀ x y, x ∈ y ↔ (E x).val ∈ (E y).val) ∧
      (∀ x : RankGround.Points height, (E (check laws.2.1 G laws.1 one x)).val = c.toEmbedding x.val) ∧
      ∀ a : RankGround.Points height,
        (E ((genericNameModel laws.2.1 G laws.1).val a)).val = (genericNameModel big.2.1 H big.1).val a.val := by
  let inc := rankInclusion height
  let big := inc.map_order_laws laws
  let H := inc.extendGeneric (rankInclusion_subsets height Q) G
  letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
  let c := checkEmbedding big.2.1 H big.1 big.2.2.1 big.2.2.2
  let h := (c.map_ordinal height.val height.ordinal).toOrdinal
  let N := genericNameModel big.2.1 H big.1
  let M := genericNameModel laws.2.1 G laws.1
  obtain ⟨L,values,checks⟩ := inc.extendGeneric_embedding (rankInclusion_subsets height Q) laws G
  have pool : N.val (cumulativeLevel height.val ×ˢ Q.val) = cumulativeLevel h.val :=
    full_rank_pool big.2.1 H big.1 big.2.2.1 big.2.2.2 height supply
  have inside (x : GenericExtension laws.2.1 G laws.1) : L.toEmbedding x ∈ cumulativeLevel h.val := by
    obtain ⟨a,rfl⟩ := M.onto x
    exact (values a).symm ▸ generic_name_rank big.2.1 H big.1 big.2.2.1 big.2.2.2 height a.property
  let f (x : GenericExtension laws.2.1 G laws.1) : RankGround.Points h := ⟨_,inside x⟩
  have onto (y : RankGround.Points h) : ∃ x, f x = y := by
    obtain ⟨a,ha,eq⟩ := (N.full_name (cumulativeLevel height.val) y.val).mp ((congrArg (fun D => y.val ∈ D) pool).mpr y.property)
    let x : RankGround.Points height := ⟨a,ha⟩
    exact ⟨M.val x,Subtype.ext ((values x).trans eq)⟩
  exact ⟨Equiv.ofBijective f ⟨fun _ _ eq => L.toEmbedding.injective (congrArg Subtype.val eq),onto⟩,
    fun x y => (L.mem_iff x y).symm,checks,values⟩

theorem rank_quotient_equiv (height : Ordinal V) [Nonempty (RankGround.Points height)]
    [(RankGround.Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {Q o one : RankGround.Points height}
    (laws : Iteration.OrderLaws Q o one) (G : GroundGeneric Q (Refines o))
    (supply : ∀ b ∈ height.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < height ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q.val ∈ cumulativeLevel μ.val) :
    let inc := rankInclusion height
    let big := inc.map_order_laws laws
    let H := inc.extendGeneric (rankInclusion_subsets height Q) G
    letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
    let c := checkEmbedding big.2.1 H big.1 big.2.2.1 big.2.2.2
    let h := (c.map_ordinal height.val height.ordinal).toOrdinal
    ∃ E : GenericExtension laws.2.1 G laws.1 ≃ RankGround.Points h,
      (∀ x y, x ∈ y ↔ (E x).val ∈ (E y).val) ∧
      ∀ x : RankGround.Points height, (E (check laws.2.1 G laws.1 one x)).val = c.toEmbedding x.val := by
  obtain ⟨E,edges,checks,_⟩ := rank_quotient_equiv_with_values height laws G supply
  exact ⟨E,edges,checks⟩

/-- Identify the full early generic rank when the generic was obtained
in the outer universe by restricting the full iteration. -/
theorem rank_quotient_equiv_from_outer (height : Ordinal V) [Nonempty (RankGround.Points height)]
    [(RankGround.Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {Q o one : RankGround.Points height}
    (laws : Iteration.OrderLaws Q o one) (G : GroundGeneric ((rankInclusion height).toEmbedding Q) (Refines ((rankInclusion height).toEmbedding o)))
    (supply : ∀ b ∈ height.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < height ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q.val ∈ cumulativeLevel μ.val) :
    let inc := rankInclusion height
    let H := inc.restrictGeneric G
    let big := inc.map_order_laws laws
    letI := generic_extension_zf big.2.1 G big.1 big.2.2.1 big.2.2.2
    let c := checkEmbedding big.2.1 G big.1 big.2.2.1 big.2.2.2
    let h := (c.map_ordinal height.val height.ordinal).toOrdinal
    ∃ E : GenericExtension laws.2.1 H laws.1 ≃ RankGround.Points h,
      (∀ x y, x ∈ y ↔ (E x).val ∈ (E y).val) ∧
      (∀ x : RankGround.Points height, (E (check laws.2.1 H laws.1 one x)).val = c.toEmbedding x.val) ∧
      ∀ a : RankGround.Points height,
        (E ((genericNameModel laws.2.1 H laws.1).val a)).val = (genericNameModel big.2.1 G big.1).val a.val := by
  let inc := rankInclusion height
  let H := inc.restrictGeneric G
  have eq := inc.extendGeneric_restrictGeneric (rankInclusion_subsets height Q) G
  have e := rank_quotient_equiv_with_values height laws H supply
  dsimp only at e
  rw [show inc.extendGeneric (rankInclusion_subsets height Q) H = G from eq] at e
  exact e

end OpenTuring.SetTheory.Forcing.RankForcing
