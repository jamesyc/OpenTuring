module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ConditionalUnionDef
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterFamily

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] noncomputable def masterName (steps orders cuts widths ranks a target graph i : V) : V :=
  let P := limitPoset steps cuts i
  let o := limitOrder steps orders cuts i
  let Q := limitPoset steps cuts a
  let q := limitOrder steps orders cuts a
  let A := rankLevyName P o (topThread i) (value widths i) (value ranks i)
  conditionalUnion P o Q q (restrictionGraph P a) (topThread a) A
    (masterFamily Q (topThread a) target graph i)

private theorem masterName_uniform_definable (steps orders cuts widths ranks graph : V) :
    ℒₛₑₜ-function₃[V] (fun a target i => masterName steps orders cuts widths ranks a target graph i) := by
  let P (e : Fin 3 → V) := limitPoset steps cuts (e 2)
  let o (e : Fin 3 → V) := limitOrder steps orders cuts (e 2)
  let Q (e : Fin 3 → V) := limitPoset steps cuts (e 0)
  let q (e : Fin 3 → V) := limitOrder steps orders cuts (e 0)
  let firstTop (e : Fin 3 → V) := topThread (e 0)
  have dP : (ℒₛₑₜ).DefinableFunction P :=
    DefinableFunction₃.comp (hF := limitPoset_defines.to_definable)
      (DefinableFunction.const steps) (DefinableFunction.const cuts) (DefinableFunction.projection 2)
  have dO : (ℒₛₑₜ).DefinableFunction o :=
    DefinableFunction₄.comp (hF := limitOrder_defines.to_definable)
      (DefinableFunction.const steps) (DefinableFunction.const orders) (DefinableFunction.const cuts) (DefinableFunction.projection 2)
  have dQ : (ℒₛₑₜ).DefinableFunction Q :=
    DefinableFunction₃.comp (hF := limitPoset_defines.to_definable)
      (DefinableFunction.const steps) (DefinableFunction.const cuts) (DefinableFunction.projection 0)
  have dOrder : (ℒₛₑₜ).DefinableFunction q :=
    DefinableFunction₄.comp (hF := limitOrder_defines.to_definable)
      (DefinableFunction.const steps) (DefinableFunction.const orders) (DefinableFunction.const cuts) (DefinableFunction.projection 0)
  have dOne : (ℒₛₑₜ).DefinableFunction firstTop := by unfold firstTop topThread; definability
  let slots : Fin 5 → (Fin 3 → V) → V :=
    ![P,o,(fun e => topThread (e 2)),(fun e => value widths (e 2)),(fun e => value ranks (e 2))]
  have defs (k : Fin 5) : (ℒₛₑₜ).DefinableFunction (slots k) := by
    fin_cases k <;> dsimp [slots]
    · exact dP
    · exact dO
    · unfold topThread
      definability
    · definability
    · definability
  have rankDef : (ℒₛₑₜ).DefinableFunction
      (fun e : Fin 5 → V => rankLevyName (e 0) (e 1) (e 2) (e 3) (e 4)) := rankLevyName_defines.to_definable
  have dA := DefinableFunction.substitution (f := slots) rankDef defs
  let familyArgs : Fin 5 → (Fin 3 → V) → V :=
    ![Q,firstTop,fun e => e 1,fun _ => graph,fun e => e 2]
  have dfamily (k : Fin 5) : (ℒₛₑₜ).DefinableFunction (familyArgs k) := by
    fin_cases k <;> dsimp [familyArgs]
    · exact dQ
    · exact dOne
    · exact DefinableFunction.projection 1
    · exact DefinableFunction.const graph
    · exact DefinableFunction.projection 2
  have family : (ℒₛₑₜ).DefinableFunction
      (fun v : Fin 5 → V => masterFamily (v 0) (v 1) (v 2) (v 3) (v 4)) := masterFamily_defines.to_definable
  let args : Fin 8 → (Fin 3 → V) → V :=
    ![P,o,Q,q,fun e => restrictionGraph (P e) (e 0),
      firstTop,fun e => rankLevyName (P e) (o e) (topThread (e 2)) (value widths (e 2)) (value ranks (e 2)),
      fun e => masterFamily (Q e) (firstTop e) (e 1) graph (e 2)]
  have ds (k : Fin 8) : (ℒₛₑₜ).DefinableFunction (args k) := by
    fin_cases k <;> dsimp [args]
    · exact dP
    · exact dO
    · exact dQ
    · exact dOrder
    · exact DefinableFunction₂.comp (hF := restrictionGraph_definable) dP (DefinableFunction.projection 0)
    · exact dOne
    · exact dA
    · exact DefinableFunction.substitution (f := familyArgs) family dfamily
  have mix : (ℒₛₑₜ).DefinableFunction
      (fun e : Fin 8 → V => conditionalUnion (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7)) :=
    conditionalUnion_defines.to_definable
  exact DefinableFunction.substitution (f := args) mix ds

private noncomputable def masterLabel (steps orders cuts widths ranks graph param i : V) : V :=
  masterName steps orders cuts widths ranks (kpair.π₁ param) (kpair.π₂ param) graph i

private theorem masterLabel_definable (steps orders cuts widths ranks graph : V) :
    ℒₛₑₜ-function₂[V] (masterLabel steps orders cuts widths ranks graph) :=
  DefinableFunction₃.comp (F := fun a b i => masterName steps orders cuts widths ranks a b graph i)
    (hF := masterName_uniform_definable steps orders cuts widths ranks graph)
    (DefinableFunction₁.comp (hF := kpair.π₁.definable) (DefinableFunction.projection 0))
    (DefinableFunction₁.comp (hF := kpair.π₂.definable) (DefinableFunction.projection 0))
    (DefinableFunction.projection 1)

private noncomputable def masterRaw (steps orders cuts widths ranks graph a b : V) : V :=
  parameterGraph (masterLabel steps orders cuts widths ranks graph)
    (masterLabel_definable steps orders cuts widths ranks graph) b (⟨a,b⟩ₖ : V)

noncomputable def masterThread (steps orders cuts widths ranks graph a b guard : V) : V :=
  let raw := masterRaw steps orders cuts widths ranks graph a b
  guard ∪ (raw \ (raw ↾ a))

theorem masterThread_definable (steps orders cuts widths ranks graph : V) :
    ℒₛₑₜ-function₃[V] (masterThread steps orders cuts widths ranks graph) := by
  have dRawGraph := parameterGraph_definable (masterLabel steps orders cuts widths ranks graph)
    (masterLabel_definable steps orders cuts widths ranks graph)
  have dRaw : ℒₛₑₜ-function₂[V] (masterRaw steps orders cuts widths ranks graph) :=
    DefinableFunction₂.comp
      (F := parameterGraph (masterLabel steps orders cuts widths ranks graph)
        (masterLabel_definable steps orders cuts widths ranks graph))
      (hF := dRawGraph) (DefinableFunction.projection 1)
      (DefinableFunction₂.comp (F := kpair) (DefinableFunction.projection 0) (DefinableFunction.projection 1))
  unfold masterThread
  definability

variable [Countable V] {steps orders cuts widths ranks graph guard : V}
local notation "P[" i "]" => limitPoset steps cuts i
local notation "R[" i "]" => limitOrder steps orders cuts i

set_option maxHeartbeats 500000 in
/-- Build the ground master thread over its fixed prefix. Uniform
bounds on the supports of all image conditions give the later cut
requirements for the mixed names themselves. -/
theorem master_thread {j : V → V} (elem : Elementary (· ∈ ·) j) (κ b height : Ordinal V)
    (low : κ ≤ height) (ab : κ ≤ b) (imageCut : j κ.val = b.val)
    (code : ∀ x ∈ cumulativeLevel height.val, value graph x = j x)
    (direct : κ.val ∈ cuts) (small : ∀ a ∈ κ.val, value steps a ∈ cumulativeLevel κ.val)
    (base : OrderLaws (P[κ.val]) (R[κ.val]) (topThread κ.val)) (guardIn : guard ∈ P[κ.val])
    (later : ∀ c ∈ cuts, IsOrdinal c → c ⊆ b.val → ¬c ⊆ κ.val → Inaccessible c)
    (moves : ∀ p ∈ P[κ.val], j p ∈ P[b.val]) :
    ∃ f : V, f = masterThread steps orders cuts widths ranks graph κ.val b.val guard ∧
      Seq f ∧ domain f = b.val ∧ f ↾ κ.val = guard ∧
      (∀ i ∈ b.val, i ∉ κ.val → value f i = masterName steps orders cuts widths ranks κ.val b.val graph i) ∧
      Support cuts b.val f := by
  let label := masterName steps orders cuts widths ranks κ.val b.val graph
  let raw := masterRaw steps orders cuts widths ranks graph κ.val b.val
  have edge (i : V) (hi : i ∈ b.val) : (⟨i,label i⟩ₖ : V) ∈ raw := by
    apply (parameterGraph_apply _ _ _ _ _ _).mpr
    exact ⟨hi,by simp only [masterLabel,label,kpair.π₁_kpair,kpair.π₂_kpair]⟩
  have rawFn : raw ∈ range raw ^ b.val := by
    apply parameterGraph_function
    intro i hi
    simpa only [masterLabel,label,kpair.π₁_kpair,kpair.π₂_kpair] using mem_range_of_kpair_mem (edge i hi)
  have old := mem_limit.mp guardIn
  let f := splice raw guard κ.val
  have fn := splice_function rawFn old.function ab
  letI := IsFunction.of_mem fn
  letI := old.fn
  have first : f ↾ κ.val = guard := (splice_restrict (subset_refl κ.val)).trans
    (IsFunction.restrict_eq_self guard κ.val (subset_of_eq old.length))
  have name (i : V) (hi : i ∈ b.val) (late : i ∉ κ.val) : value f i = label i :=
    value_of_entry ((splice_edge raw guard κ.val i (label i)).mpr
      (.inr ⟨edge i hi,late⟩))
  have computed : f = masterThread steps orders cuts widths ranks graph κ.val b.val guard := by
    apply mem_ext_iff.mpr
    intro z
    change z ∈ f ↔ z ∈ guard ∪ (raw \ (raw ↾ κ.val))
    constructor
    · intro hz
      obtain ⟨i,_,x,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn z hz)
      rcases (splice_edge raw guard κ.val i x).mp hz with prior | ⟨tail,outside⟩
      · exact mem_union_iff.mpr (.inl prior)
      · exact mem_union_iff.mpr (.inr (mem_sdiff_iff.mpr
          ⟨tail,fun restrained => outside (kpair_mem_restrict_iff.mp restrained).2⟩))
    · intro hz
      rcases mem_union_iff.mp hz with oldEntry | tailEntry
      · obtain ⟨i,_,x,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function old.function z oldEntry)
        exact (splice_edge raw guard κ.val i x).mpr (.inl oldEntry)
      · obtain ⟨rawEntry,absent⟩ := mem_sdiff_iff.mp tailEntry
        obtain ⟨i,_,x,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function rawFn z rawEntry)
        exact (splice_edge raw guard κ.val i x).mpr (.inr ⟨rawEntry,fun hi => absent (kpair_mem_restrict_iff.mpr ⟨rawEntry,hi⟩)⟩)
  refine ⟨f,computed,⟨inferInstance,b.val,domain_eq_of_mem_function fn,b.ordinal⟩,domain_eq_of_mem_function fn,first,name,?_⟩
  intro c hc oc cb
  by_cases early : c ⊆ κ.val
  · obtain ⟨v,hv,quiet⟩ := old.support c hc oc early
    refine ⟨v,hv,fun i hi late => ?_⟩
    rw [← ClosedChoice.restricted_value fn ab (early i hi),first]
    exact quiet i hi late
  · let cut := oc.toOrdinal
    have kc : κ < cut := lt_of_not_ge early
    have big := later c hc oc cb early
    obtain ⟨d,hd,quiet⟩ := direct_images_bounded_support elem κ height cut low kc code direct hc big small
      (imageCut.symm ▸ cb) (fun p hp => imageCut.symm ▸ moves p hp)
    let point := (oc.of_mem hd).toOrdinal
    have bound : max κ point < cut := max_lt_iff.mpr ⟨kc,hd⟩
    refine ⟨(max κ point).val,bound,fun i hi late => ?_⟩
    have ik : i ∉ κ.val := fun h => late ((le_max_left κ point) i h)
    have id : i ∉ d := fun h => late ((le_max_right κ point) i h)
    rw [name i (cb i hi) ik]
    apply mem_ext_iff.mpr
    intro z
    refine ⟨fun hz => ?_,fun hz => (not_mem_empty hz).elim⟩
    let row := (b.ordinal.of_mem (cb i hi)).toOrdinal
    have kr : κ ≤ row := le_of_not_gt ik
    let π := restrictionGraph (P[i]) κ.val
    have typed : π ∈ P[κ.val] ^ P[i] :=
      restrictionGraph_function (steps := steps) (cuts := cuts) (a := κ) (height := row) kr
    obtain ⟨child,_,t,ht,_,B,_,select,u,_,edge,_⟩ := (conditionalUnion_entry _ _ _ _ _ _ _ _ z).mp hz
    have qt := (mem_of_mem_functions typed (function_value_entry typed ht)).2
    obtain ⟨H,gt⟩ := ground_generic_exists qt base.1 base.2.1
    let x := check base.2.1 H base.1 (topThread κ.val)
    have selection := (generic_below_truth base.2.1 base.1 H (.mem 0 1 : Formula 2)
      ![checkName (topThread κ.val) B,masterFamily (P[κ.val]) (topThread κ.val) b.val graph i]).mpr ⟨value π t,gt,select⟩
    have hit : x B ∈ (genericNameModel base.2.1 H base.1).val
        (masterFamily (P[κ.val]) (topThread κ.val) (j κ.val) graph i) := by rw [imageCut]; exact selection
    have family := masterFamily_reads (κ := κ) (height := height) (steps := steps) (cuts := cuts)
      (order := R[κ.val]) (one := topThread κ.val) (g := graph) base.2.1 H base.1 elem low code direct small i (x B)
    obtain ⟨p,gp,eq⟩ := family.mp hit
    have same : B = value (j p) i := check_injective base.2.1 H base.1 base.2.2.1 base.2.2.2 eq
    exact (not_mem_empty (same.trans (quiet p (H.condition _ gp) i hi id) ▸ edge)).elim

end OpenTuring.SetTheory.Forcing.Iteration
