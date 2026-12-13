module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankShortChoice

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open RankGround OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.MembershipEndEmbedding
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (height : Ordinal V) [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem rank_small_domain (γ D : Points height) :
    SmallDomain γ D ↔ SmallDomain γ.val D.val := by
  let U (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  constructor
  · rintro ⟨α,ha,g,gf,onto⟩
    refine ⟨α.val,ha,g.val,(class_function_iff (P := U) g α D).mp gf,?_⟩
    exact (class_range_val (P := U) g).symm.trans (congrArg Subtype.val onto)
  · rintro ⟨α,ha,g,gf,onto⟩
    let a : Points height := ⟨α,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ γ.property _ ha⟩
    let box := a ×ˢ D
    have boxEq : box.val = α ×ˢ D.val := (rankInclusion height).map_product a D
    have bound : g ⊆ box.val := boxEq.symm ▸ subset_prod_of_mem_function gf
    let p : Points height := ⟨g,RankGround.subset_small height box.property bound⟩
    refine ⟨a,ha,p,(class_function_iff (P := U) p a D).mpr gf,Subtype.ext ?_⟩
    exact (class_range_val (P := U) p).trans onto

/-- All graphs used to describe a Levy condition, including its
ordinal-domain enumeration, already lie in the transitive rank. -/
theorem rank_levy_agreement (γ X : Points height) :
    (levy γ X).val = levy γ.val X.val := by
  let U (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let tr := OpenTuring.SetTheory.Rank.level_transitive height
  let e := rankInclusion height
  let box := (γ ×ˢ X) ×ˢ (⋃ˢ X)
  have boxEq : e.toEmbedding box = (γ.val ×ˢ X.val) ×ˢ ⋃ˢ X.val := by
    change e.toEmbedding ((γ ×ˢ X) ×ˢ (⋃ˢ X)) = _
    rw [e.map_product,e.map_product,e.map_sUnion]; rfl
  have member (p : Points height) : p ∈ levy γ X ↔ p.val ∈ levy γ.val X.val := by
    have shape : (p ⊆ box) ↔ p.val ⊆ (γ.val ×ˢ X.val) ×ˢ ⋃ˢ X.val := by
      rw [← boxEq]
      exact TransitiveClass.subset_iff (P := U) p box
    have func : IsFunction p ↔ IsFunction p.val := by
      have f := class_function_iff (P := U) p (domain p) (range p)
      rw [class_domain_val (P := U),class_range_val (P := U)] at f
      exact ⟨fun h => IsFunction.of_mem (f.mp (IsFunction.mem_function p (hf := h))),
        fun h => IsFunction.of_mem (f.mpr (IsFunction.mem_function p.val (hf := h)))⟩
    have small : SmallDomain γ (domain p) ↔ SmallDomain γ.val (domain p.val) :=
      (rank_small_domain height γ (domain p)).trans
        (Iff.of_eq (congrArg (SmallDomain γ.val) (class_domain_val (P := U) p)))
    rw [mem_levy,mem_levy]
    refine and_congr shape (and_congr func (and_congr small ?_))
    constructor
    · intro allowed i x y edge
      obtain ⟨inside,last⟩ := pair_components_in tr (tr.transitive _ p.property _ edge)
      obtain ⟨first,middle⟩ := pair_components_in tr inside
      let i' : Points height := ⟨i,first⟩
      let x' : Points height := ⟨x,middle⟩
      let y' : Points height := ⟨y,last⟩
      have raw : (⟨(⟨i'.val,x'.val⟩ₖ : V),y'.val⟩ₖ : V) ∈ p.val := edge
      rw [← class_kpair_val (P := U) i' x'] at raw
      exact allowed i' x' y' ((class_entry_iff (P := U) p (⟨i',x'⟩ₖ : Points height) y').mpr raw)
    · intro allowed i x y edge
      have raw := (class_entry_iff (P := U) p (⟨i,x⟩ₖ : Points height) y).mp edge
      have eq : (⟨i,x⟩ₖ : Points height).val = (⟨i.val,x.val⟩ₖ : V) := e.map_kpair i x
      exact allowed i.val x.val y.val
        ((congrArg (fun z : V => (⟨z,y.val⟩ₖ : V) ∈ p.val) eq).mp raw)
  apply mem_ext_iff.mpr
  intro p
  constructor
  · intro hp
    let p' : Points height := ⟨p,tr.transitive _ (levy γ X).property _ hp⟩
    exact (member p').mp hp
  · intro hp
    have bound : p ⊆ box.val := by
      change p ⊆ e.toEmbedding box
      rw [boxEq]
      exact (mem_levy.mp hp).1
    let p' : Points height := ⟨p,RankGround.subset_small height box.property bound⟩
    exact (member p').mpr hp

/-- The Levy interpretation test for bounded names is absolute between
the early rank generic and the outer generic. -/
theorem rank_levy_name_test_from_outer {Q o one : Points height} (laws : Iteration.OrderLaws Q o one)
    (G : GroundGeneric ((rankInclusion height).toEmbedding Q) (Refines ((rankInclusion height).toEmbedding o)))
    (supply : ∀ b ∈ height.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < height ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q.val ∈ cumulativeLevel μ.val)
    [Countable (Points height)] (A γ : Points height) (δ : Ordinal (Points height)) :
    let e := rankInclusion height
    let H := e.restrictGeneric G
    let big := e.map_order_laws laws
    letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
    letI := generic_extension_zf big.2.1 G big.1 big.2.2.1 big.2.2.2
    let c := checkEmbedding big.2.1 G big.1 big.2.2.1 big.2.2.2
    (genericNameModel laws.2.1 H laws.1).val A =
      levy (check laws.2.1 H laws.1 one γ) (cumulativeLevel (check laws.2.1 H laws.1 one δ.val)) ↔
    (genericNameModel big.2.1 G big.1).val A.val =
      levy (c.toEmbedding γ.val) (cumulativeLevel (c.toEmbedding δ.val.val)) := by
  let e := rankInclusion height
  let H := e.restrictGeneric G
  let big := e.map_order_laws laws
  letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
  letI := generic_extension_zf big.2.1 G big.1 big.2.2.1 big.2.2.2
  let c := checkEmbedding big.2.1 G big.1 big.2.2.1 big.2.2.2
  let h := (c.map_ordinal height.val height.ordinal).toOrdinal
  let N := genericNameModel laws.2.1 H laws.1
  let g := check laws.2.1 H laws.1 one γ
  let d := check laws.2.1 H laws.1 one δ.val
  obtain ⟨E,edges,checks,values⟩ := rank_quotient_equiv_from_outer height laws G supply
  letI : Nonempty (Points h) := ⟨E g⟩
  letI : (Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := zf_of_membership_equiv E edges
  have slots : E ∘ (![N.val A,g,d] : Fin 3 → GenericExtension laws.2.1 H laws.1) = ![E (N.val A),E g,E d] := by
    funext i
    fin_cases i <;> rfl
  have formula := Formula.eval_equiv E (· ∈ ·) (· ∈ ·) edges rankLevyExpr ![N.val A,g,d]
  rw [slots] at formula
  have expr : N.val A = levy g (cumulativeLevel d) ↔ E (N.val A) = levy (E g) (cumulativeLevel (E d)) :=
    (rankLevy_eval _ _ _).symm.trans (formula.trans (rankLevy_eval _ _ _))
  let d₀ := (e.map_ordinal _ δ.ordinal).toOrdinal
  let d₁ := (c.map_ordinal d₀.val d₀.ordinal).toOrdinal
  have dLow : d₀ < height := (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff d₀ height).mp δ.val.property
  have dFits : d₁ < h := Ordinal.lt_def.mpr ((c.mem_iff _ _).mpr dLow)
  let U (x : GenericExtension big.2.1 G big.1) := x ∈ cumulativeLevel h.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive h).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points h))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  have names (r : Ordinal (GenericExtension big.2.1 G big.1)) (hr : r ≤ d₁) : U r.val :=
    (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff r h).mpr (lt_of_le_of_lt hr dFits)
  have de : E d = ⟨d₁.val,names d₁ le_rfl⟩ := Subtype.ext (checks δ.val)
  have levelEq : (cumulativeLevel (E d)).val = cumulativeLevel d₁.val := by
    rw [de]
    exact TransitiveClass.cumulativeLevel_val_through (P := U) d₁
      (OpenTuring.SetTheory.Rank.level_in_level h (Ordinal.lt_def.mp dFits)) names d₁ le_rfl
  have move := expr.trans (show E (N.val A) = levy (E g) (cumulativeLevel (E d)) ↔
      (E (N.val A)).val = (levy (E g) (cumulativeLevel (E d))).val from ⟨congrArg Subtype.val,Subtype.ext⟩)
  rw [values A,rank_levy_agreement h (E g) (cumulativeLevel (E d)),levelEq] at move
  have ge : (E g).val = c.toEmbedding γ.val := checks γ
  rw [ge] at move
  exact move

end OpenTuring.SetTheory.Forcing.RankForcing
