module
public import OpenTuring.Theory.I0.ReverseCritical
public import OpenTuring.SetTheory.Rank.FoundationOmega
public import OpenTuring.SetTheory.Recursion.FoundationSequences
import OpenTuring.SetTheory.Recursion.FoundationOrbit

/-! The critical orbit of an internally coded rank embedding. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure RankCriticalOrbit (height critical g s : V) : Prop where
  indexed : s ∈ height ^ (ω : V)
  starts : znth s 0 = critical
  follows : ∀ n ∈ (ω : V), ⟨znth s n, znth s (SetTheory.succ n)⟩ₖ ∈ g
  increases : ∀ n ∈ (ω : V), znth s n ∈ znth s (SetTheory.succ n)

/-- The internal natural numbers index the critical orbit. The whole
graph belongs to the carrier one level above the base rank. -/
theorem rank_critical_orbit (γ κ : Ordinal V) (closed : ∀ α < γ, α.succ < γ) {g : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g)
    (below : κ < γ) (moved : ⟨κ.val,κ.val⟩ₖ ∉ g) (fixed : ∀ a ∈ κ.val, ⟨a,a⟩ₖ ∈ g) :
    ∃ s ∈ cumulativeLevel γ.succ.val, RankCriticalOrbit γ.val κ.val g s := by
  let D := cumulativeLevel γ.succ.succ.val
  have gd : cumulativeLevel γ.val ⊆ D :=
    cumulativeLevel_mono (le_of_lt (γ.lt_succ.trans γ.succ.lt_succ))
  obtain ⟨hIn,hEdge⟩ := rank_graph_fixes_height γ fn elementary
  let h : StagePoint D := ⟨γ.val,cumulativeLevel_mono (le_of_lt γ.succ.lt_succ) _ hIn⟩
  have fixedH : (graphMap fn h).val = γ.val :=
    (exists_unique_of_mem_function fn h.val h.property).unique (graphMap_entry fn h) hEdge
  let point (a : V) (ha : a ∈ γ.val) : StagePoint D := ⟨a,gd _ (OpenTuring.SetTheory.Rank.ordinal_subset_level γ a ha)⟩
  have remains (a : V) (ha : a ∈ γ.val) : value g a ∈ γ.val := by
    let p := point a ha
    have law := graphMap_elementary fn elementary “x h. x ∈ h” ![p,h]
    change a ∈ γ.val ↔ value g a ∈ (graphMap fn h).val at law
    rw [fixedH] at law
    exact law.mp ha
  have monotone (a b : V) (ha : a ∈ γ.val) (hb : b ∈ γ.val) (ab : a ∈ b) :
      value g a ∈ value g b := by
    have law := graphMap_elementary fn elementary “a b. a ∈ b” ![point a ha,point b hb]
    change a ∈ b ↔ value g a ∈ value g b at law
    exact law.mp ab
  have remainsEdge (a : V) (ha : a ∈ γ.val) : ⟨a,value g a⟩ₖ ∈ g :=
    graphMap_entry fn (point a ha)
  have first : κ.val ∈ value g κ.val := by
    let b := (IsOrdinal.of_mem (remains κ.val below)).toOrdinal
    rcases lt_trichotomy κ b with rise | eq | fall
    · exact rise
    · have same : value g κ.val = κ.val := (congrArg Ordinal.val eq).symm
      have edge := remainsEdge κ.val below
      rw [same] at edge
      exact (moved edge).elim
    · have atB := remainsEdge b.val (remains κ.val below)
      have same := (exists_unique_of_mem_function fn b.val (point b.val (remains κ.val below)).property).unique
        atB (fixed b.val fall)
      have impossible := monotone b.val κ.val (remains κ.val below) below fall
      rw [same] at impossible
      exact (mem_irrefl b.val impossible).elim
  have nextDef : ℒₛₑₜ-function₁[V] (value g) := by definability
  obtain ⟨s, sFn, start, orbit⟩ :=
    OpenTuring.SetTheory.Recursion.boundedIncreasingOrbit (value g) nextDef below remains monotone first
  have omegaBelow : (ω : V) ⊆ γ.val := by
    apply naturalNumber_induction (P := fun n => n ∈ γ.val) (by definability)
    · change (⊥ : Ordinal V) < γ
      exact lt_of_le_of_lt bot_le below
    · intro n _ prev
      exact closed (IsOrdinal.of_mem prev).toOrdinal prev
  refine ⟨s, ?_, sFn, start, ?_, fun n hn => (orbit n hn).2.2⟩
  · rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    intro p hp
    obtain ⟨n,hn,a,ha,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function sFn p hp)
    exact kpair_mem_level closed (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ (omegaBelow n hn)) (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ ha)
  · intro n hn
    rw [(orbit n hn).2.1]
    exact remainsEdge _ (orbit n hn).1

private def ordinalSuccessorDef : SetTheorySemisentence 2 :=
  “x y. x ∈ y ∧ (∀ i ∈ x, i ∈ y) ∧ (∀ i ∈ y, i = x ∨ i ∈ x)”

private theorem successor_stage {D : V} (trans : IsTransitive D) (x y : StagePoint D) :
    ordinalSuccessorDef.Evalb ![x, y] ↔ y.val = succ x.val := by
  simp [ordinalSuccessorDef]
  rw [show y.val = succ x.val ↔ ∀ i : V, i ∈ y.val ↔ i = x.val ∨ i ∈ x.val from by
    rw [mem_ext_iff]
    simp only [mem_succ_iff]]
  constructor
  · rintro ⟨inside, sub, bound⟩ i
    exact ⟨fun hi => (bound i (trans.transitive _ y.property _ hi) hi).imp_left (congrArg Subtype.val),
      fun hi => hi.elim (fun h => h.symm ▸ inside) (fun hx => sub i (trans.transitive _ x.property _ hx) hx)⟩
  · intro agrees
    exact ⟨(agrees _).mpr (.inl rfl), fun i _ hi => (agrees i).mpr (.inr hi),
      fun i _ hi => ((agrees i).mp hi).imp_left Subtype.ext⟩

private theorem empty_stage {D : V} (trans : IsTransitive D) (x : StagePoint D) :
    (“x. ∀ i, ¬ i ∈ x” : SetTheorySemisentence 1).Evalb ![x] ↔ x.val = ∅ := by
  simp [mem_ext_iff]
  exact ⟨fun h i hi => h i (trans.transitive _ x.property _ hi) hi, fun h i _ hi => h i hi⟩


/-- Membership elementarity transports the bounded successor relation. -/
theorem rank_graph_maps_succ {D g : V} (tr : IsTransitive D) (fn : g ∈ D ^ D)
    (elementary : PreservesSatisfaction D D g) {x : V} (inside : x ∈ D)
    (next : succ x ∈ D) (fixed : ⟨x,x⟩ₖ ∈ g) : ⟨succ x,succ x⟩ₖ ∈ g := by
  let a : StagePoint D := ⟨x,inside⟩
  let b : StagePoint D := ⟨succ x,next⟩
  have same : (graphMap fn a).val = x :=
    (exists_unique_of_mem_function fn x a.property).unique (graphMap_entry fn a) fixed
  have law := graphMap_elementary fn elementary ordinalSuccessorDef ![a,b]
  have args : graphMap fn ∘ (![a,b] : Fin 2 → StagePoint D) =
      ![graphMap fn a,graphMap fn b] := Matrix.fun_eq_vec_two _
  rw [args,successor_stage tr,successor_stage tr] at law
  have eq : (graphMap fn b).val = succ x := by
    have result := law.mp rfl
    rw [same] at result
    exact result
  have result := graphMap_entry fn b
  rwa [eq] at result

/-- Membership elementarity on a transitive stage fixes every natural
that the stage contains. The induction takes place in the ZF model. -/
theorem rank_graph_fixes_naturals {D g : V} (tr : IsTransitive D) (fn : g ∈ D ^ D)
    (elementary : PreservesSatisfaction D D g) (contains : (ω : V) ⊆ D) :
    ∀ n ∈ (ω : V), ⟨n,n⟩ₖ ∈ g := by
  have edges := (edge_defines (V := V)).to_definable
  apply naturalNumber_induction (P := fun n => ⟨n,n⟩ₖ ∈ g) (by definability)
  · let z : StagePoint D := ⟨0,contains _ zero_mem_ω⟩
    have law := graphMap_elementary fn elementary “x. ∀ i, ¬ i ∈ x” ![z]
    have args : graphMap fn ∘ (![z] : Fin 1 → StagePoint D) = ![graphMap fn z] :=
      Matrix.fun_eq_vec_one _
    rw [args,empty_stage tr,empty_stage tr] at law
    have eq : (graphMap fn z).val = 0 := law.mp rfl
    have result := graphMap_entry fn z
    rw [eq] at result
    exact result
  · intro n hn ih
    exact rank_graph_maps_succ tr fn elementary (contains _ hn) (contains _ (ω_succ_closed hn)) ih

/-- A coded elementary map on a transitive stage fixes the model's ω
whenever ω belongs to that stage. -/
theorem rank_graph_fixes_omega {D g : V} (tr : IsTransitive D) (fn : g ∈ D ^ D)
    (elementary : PreservesSatisfaction D D g) (inside : (ω : V) ∈ D) :
    ⟨(ω : V),(ω : V)⟩ₖ ∈ g := by
  let a : StagePoint D := ⟨ω,inside⟩
  have law := graphMap_elementary fn elementary leastLimitDef ![a]
  have args : graphMap fn ∘ (![a] : Fin 1 → StagePoint D) = ![graphMap fn a] :=
    Matrix.fun_eq_vec_one _
  have ordinalLaw := graphMap_elementary fn elementary IsOrdinal.dfn ![a]
  rw [args,ordinal_in_transitive_iff tr,ordinal_in_transitive_iff tr] at ordinalLaw
  have ordinal := ordinalLaw.mp IsOrdinal.ω
  rw [args,leastLimit_stage_iff tr a IsOrdinal.ω,leastLimit_stage_iff tr _ ordinal] at law
  have result := graphMap_entry fn a
  rwa [law.mp rfl] at result

end OpenTuring.Theory.I0
