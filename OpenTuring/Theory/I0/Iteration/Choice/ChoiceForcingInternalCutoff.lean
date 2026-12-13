module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOrbitAssertion
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankQuotient
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingReflectionInRank

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines)
open OpenTuring.Theory.I0.Iteration
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V W : Type} [SetStructure V] [Nonempty V] [SetStructure W] [Nonempty W]

private theorem zf_of_membership_equiv [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (E : V ≃ W)
    (member : ∀ x y, x ∈ y ↔ E x ∈ E y) : W↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  constructor
  intro σ hσ
  let φ := OpenTuring.FirstOrder.MembershipFragment.lower σ id Empty.elim
  have src := (OpenTuring.FirstOrder.MembershipFragment.closed_eval σ).mpr (Theory.models V 𝗭𝗙 hσ)
  have moved := (OpenTuring.FirstOrder.MembershipFragment.Formula.eval_equiv E (· ∈ ·) (· ∈ ·) member φ ![]).mp src
  apply (OpenTuring.FirstOrder.MembershipFragment.closed_eval σ).mp
  exact (Subsingleton.elim (E ∘ (![] : Fin 0 → V)) (![] : Fin 0 → W)) ▸ moved

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Rank reflection as evaluated by the model building the Woodin
iteration. Its own ordinal height is external to the model. -/
@[expose] def ReflectsAllRanks (δ : V) : Prop :=
  ∀ cut ∈ δ, ∀ t, IsOrdinal t → δ ∈ t → ∀ A ∈ cumulativeLevel t, CapturesRank cut δ t A

def allRanksDef : SetTheorySemisentence 1 :=
  “k. ∀ cut ∈ k, ∀ t, !IsOrdinal.dfn t → k ∈ t → ∃ T, !cumulativeLevelDef T t ∧ ∀ A ∈ T, !capturesRankDef cut k t A”

theorem reflectsAll_defined : ℒₛₑₜ-predicate[V] ReflectsAllRanks via allRanksDef := by
  exact .mk fun v => by simp [allRanksDef,ReflectsAllRanks,IsOrdinal.defined.iff,cumulativeLevel_defines.iff,capturesRank_defines.iff,
    Matrix.comp_vecCons',Matrix.vec_single_eq_const,Function.comp_def]

private theorem iso_preserves_reflection [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (E : V ≃ W) (member : ∀ x y, x ∈ y ↔ E x ∈ E y)
    (x : V) : ReflectsAllRanks x ↔ ReflectsAllRanks (E x) := by
  let φ := OpenTuring.FirstOrder.MembershipFragment.lower allRanksDef id Empty.elim
  have test {T : Type} [SetStructure T] [Nonempty T] [T↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (v : Fin 1 → T) :
      φ.eval (· ∈ ·) v ↔ ReflectsAllRanks (v 0) := by
    have lower : φ.eval (· ∈ ·) v ↔ allRanksDef.Evalb v := by
      simpa only [φ,Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1] using OpenTuring.FirstOrder.MembershipFragment.lower_eval allRanksDef id Empty.elim v
    exact lower.trans (reflectsAll_defined.iff _)
  exact (test ![x]).symm.trans ((OpenTuring.FirstOrder.MembershipFragment.Formula.eval_equiv E (· ∈ ·) (· ∈ ·) member φ ![x]).trans (test _))

/-- Given the outer forcing assertion, reflection holds inside the
actual intermediate extension of the rank that computes the schedule. -/
theorem rank_ground_generic_cutoff [Countable V] (height : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (omegaIn : Ordinal.ω (V := V) < height)
    [Nonempty (RankGround.Points height)] [(RankGround.Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {δ Q o one : RankGround.Points height} (ind : IndestructibleReflection height.val δ.val)
    (q : Q.val ∈ cumulativeLevel δ.val) (ord : o.val ∈ cumulativeLevel δ.val)
    (laws : Iteration.OrderLaws Q o one) (G : GroundGeneric Q (Refines o))
    (supply : ∀ b ∈ height.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < height ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q.val ∈ cumulativeLevel μ.val) :
    letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
    ReflectsAllRanks (check laws.2.1 G laws.1 one δ) := by
  let inc := MembershipEndEmbedding.rankInclusion height
  let big := inc.map_order_laws laws
  let H := inc.extendGeneric (MembershipEndEmbedding.rankInclusion_subsets height Q) G
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
  let c := checkEmbedding big.2.1 H big.1 big.2.2.1 big.2.2.2
  let h := (c.map_ordinal height.val height.ordinal).toOrdinal
  obtain ⟨E,member,old⟩ := rank_quotient_equiv height laws G supply
  letI : Nonempty (RankGround.Points h) := ⟨E (check laws.2.1 G laws.1 one δ)⟩
  letI : (RankGround.Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := zf_of_membership_equiv E member
  have actual := ind.in_generic q ord big H
  let k := E (check laws.2.1 G laws.1 one δ)
  have atK : k.val = c.toEmbedding δ.val := old δ
  have cl : OpenTuring.SetTheory.Rank.SuccClosed h := by
    intro β hb
    obtain ⟨a,ha,eq⟩ := (c.mem_image_iff β.val height.val).mp hb
    let α := (height.ordinal.of_mem ha).toOrdinal
    change succ β.val ∈ c.toEmbedding height.val
    rw [eq,← c.map_succ]
    exact (c.mem_iff _ _).mpr (closed α ha)
  have hi : (ω : GenericExtension big.2.1 H big.1) ∈ cumulativeLevel h.val :=
    OpenTuring.SetTheory.Rank.ordinal_subset_level h _ ((congrArg (fun z => z ∈ h.val) c.map_omega).mp ((c.mem_iff _ _).mpr omegaIn))
  apply (iso_preserves_reflection E member _).mpr
  intro cut low t ot kt A ha
  apply RankGround.capture_inside_rank h cl hi k _ cut t A low ot kt ha
  exact (congrArg (ReflectsRanks h.val) atK).mpr actual

end OpenTuring.SetTheory.Forcing.RankForcing
