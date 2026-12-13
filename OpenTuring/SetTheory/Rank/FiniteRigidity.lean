module
public import OpenTuring.SetTheory.Rank.FoundationSemantics

/-! Rigidity of internally finite cumulative levels. The proof uses only
preservation of membership, subsets, the empty set, and power sets. A definable
fixed-point predicate supplies the language needed for internal induction;
no particular graph or truth coding is privileged. -/
@[expose] public section
namespace OpenTuring.SetTheory.Rank
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure RankMapLaws {D : V} (f : {x : V // x ∈ D} → {x : V // x ∈ D}) : Prop where
  member (x y : {x : V // x ∈ D}) : x.val ∈ y.val ↔ (f x).val ∈ (f y).val
  subset (x y : {x : V // x ∈ D}) : x.val ⊆ y.val → (f x).val ⊆ (f y).val
  empty (x : {x : V // x ∈ D}) : x.val = ∅ → (f x).val = ∅
  power (x y : {x : V // x ∈ D}) : y.val = ℘ x.val → (f y).val = ℘ (f x).val

theorem RankMapLaws.fixed_from_bounds {D : V} {f : {x : V // x ∈ D} → {x : V // x ∈ D}} (fragment : RankMapLaws f) (transitive : IsTransitive D)
    (B x : {x : V // x ∈ D}) (original : x.val ⊆ B.val) (image : (f x).val ⊆ B.val)
    (pointwise : ∀ z : {x : V // x ∈ D}, z.val ∈ B.val → f z = z) : f x = x := by
  apply Subtype.ext
  apply mem_ext_iff.mpr
  intro z
  have reflects (h : z ∈ B.val) : z ∈ x.val ↔ z ∈ (f x).val := by
    let b : {x : V // x ∈ D} := ⟨z, transitive.transitive _ B.property z h⟩
    have preserves := fragment.member b x
    rw [pointwise b h] at preserves
    exact preserves
  exact ⟨fun h => (reflects (image z h)).mpr h, fun h => (reflects (original z h)).mp h⟩

private def FixedBelow (fixed : V → Prop) (α n : V) : Prop :=
  n ⊆ α → (∀ x ∈ cumulativeLevel n, fixed x) ∧
    (n ∈ α → fixed (cumulativeLevel n))

private theorem fixedBelow_definable {fixed : V → Prop}
    (defined : ℒₛₑₜ-predicate[V] fixed) (α : V) : ℒₛₑₜ-predicate[V] (FixedBelow fixed α) := by
  unfold FixedBelow
  have level := cumulativeLevel_defined (V := V)
  definability

/-- Every point is fixed when the height is an internal natural number. -/
theorem RankMapLaws.identity_of_finite {D : V} (α : Ordinal V)
    (shape : D = cumulativeLevel (α : V))
    {f : {x : V // x ∈ D} → {x : V // x ∈ D}} (laws : RankMapLaws f)
    {fixed : V → Prop} (defined : ℒₛₑₜ-predicate[V] fixed)
    (reads : ∀ x : {x : V // x ∈ D}, fixed x.val ↔ f x = x)
    (finite : (α : V) ∈ (ω : V)) : ∀ x, f x = x := by
  have transitive : IsTransitive D := shape.symm ▸ level_transitive α
  have point (n : V) (below : n ∈ (α : V)) : cumulativeLevel n ∈ D := shape.symm ▸ level_in_level α below
  have invariant : ∀ n ∈ (ω : V), FixedBelow fixed (α : V) n := by
    refine naturalNumber_induction (FixedBelow fixed (α : V)) (fixedBelow_definable defined (α : V)) ?_ ?_
    · intro _
      refine ⟨fun x hx => ?_, fun below => ?_⟩
      · rw [level_zero (V := V)] at hx
        exact (not_mem_empty hx).elim
      · let e : {x : V // x ∈ D} := ⟨cumulativeLevel (0 : V), point 0 below⟩
        exact (reads e).mpr (Subtype.ext ((laws.empty e level_zero).trans level_zero.symm))
    · intro n hn ih bound
      have nLe : n ⊆ (α : V) := fun z hz => bound z (mem_succ_iff.mpr (.inr hz))
      have nIn : n ∈ (α : V) := bound n (mem_succ_self n)
      have previous := ih nLe
      let old : {x : V // x ∈ D} := ⟨cumulativeLevel n, point n nIn⟩
      have oldFixed : f old = old := (reads old).mp (previous.2 nIn)
      let β : Ordinal V := (IsOrdinal.nat hn).toOrdinal
      have asPower : cumulativeLevel (SetTheory.succ n) = ℘ old.val := OpenTuring.SetTheory.Rank.level_succ β
      refine ⟨fun x hx => ?_, fun below => ?_⟩
      · have belongs : x ∈ D := shape.symm ▸ cumulativeLevel_mono (a := β.succ) (b := α) bound x hx
        let value : {x : V // x ∈ D} := ⟨x, belongs⟩
        have original : value.val ⊆ old.val := mem_power_iff.mp (asPower ▸ hx)
        have image : (f value).val ⊆ old.val := oldFixed ▸ laws.subset value old original
        exact (reads value).mpr (laws.fixed_from_bounds transitive old value original image
          (fun z hz => (reads z).mp (previous.1 z.val hz)))
      · let next : {x : V // x ∈ D} := ⟨cumulativeLevel (SetTheory.succ n), point _ below⟩
        have power := laws.power old next asPower
        rw [oldFixed, ← asPower] at power
        exact (reads next).mpr (Subtype.ext power)
  intro x
  exact (reads x).mp ((invariant α finite (subset_refl _)).1 x.val (shape ▸ x.property))

end OpenTuring.SetTheory.Rank
