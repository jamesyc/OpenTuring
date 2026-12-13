module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ConditionalUnionDef

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q oq one : V}
variable (tr : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines oq a b → Refines oq b c → Refines oq a c)
variable (rf : ∀ a ∈ Q, Refines oq a a)

/-- Record which threads a prefix can select, together with the condition
that makes the selection. The guard restricts it to the cone on which
the name has been forced to be a descending sequence. -/
theorem selection_weights (threads one guard family : V) :
    ∃ D ⊆ threads ×ˢ Q, ∀ p q : V, (⟨p,q⟩ₖ : V) ∈ D ↔
      p ∈ threads ∧ q ∈ Q ∧ Refines oq q guard ∧
        ForcesBelow Q oq q (.mem 0 1 : Formula 2) ![checkName one p,family] := by
  let hits (p q : V) := ForcesBelow Q oq q (.mem 0 1 : Formula 2) ![checkName one p,family]
  have dh : ℒₛₑₜ-relation[V] hits := definable_below_pair (.mem 0 1 : Formula 2) Q oq _ _ _
    (DefinableFunction.projection 1)
    (DefinableFunction₁.comp (F := checkName one) (hF := checkName_definable one) (DefinableFunction.projection 0))
    (DefinableFunction.const family)
  let pred (p q : V) := Refines oq q guard ∧ hits p q
  have dp : ℒₛₑₜ-relation[V] pred := by unfold pred Refines; definability
  exact ⟨boundedRelationGraph threads Q pred dp,fun z hz => (mem_boundedRelationGraph.mp hz).1,
    fun _ _ => boundedRelationGraph_reads⟩

private noncomputable def weightedEntry (one i z : V) : V := ⟨checkName one (value (kpair.π₁ z) i),kpair.π₂ z⟩ₖ

private theorem weight_def (one : V) : ℒₛₑₜ-function₂[V] (weightedEntry one) := by
  have := checkName_definable (V := V) one
  unfold weightedEntry
  definability

/-- All coordinate families come from the same set of selected threads.
In the prefix extension they consist of checked ground row names. -/
noncomputable def residualColumn (one D i : V) : V :=
  range (parameterGraph _ (weight_def one) D i)

theorem residualColumn_definable (one D : V) : ℒₛₑₜ-function₁[V] (residualColumn one D) := by
  have := parameterGraph_definable _ (weight_def one)
  unfold residualColumn
  definability

theorem residualColumn_reads [Countable V] {P D guard family : V} (sub : D ⊆ P ×ˢ Q)
    (entry : ∀ p q : V, (⟨p,q⟩ₖ : V) ∈ D ↔ p ∈ P ∧ q ∈ Q ∧ Refines oq q guard ∧
      ForcesBelow Q oq q (.mem 0 1 : Formula 2) ![checkName one p,family])
    (guardIn : guard ∈ Q) (H : GroundGeneric Q (Refines oq)) (i : V) (z : GenericExtension tr H rf) :
    let N := genericNameModel tr H rf
    let j := check tr H rf one
    z ∈ N.val (residualColumn one D i) ↔ H.holds guard ∧ ∃ p ∈ P, j p ∈ N.val family ∧ z = j (value p i) := by
  let N := genericNameModel tr H rf
  let row := residualColumn one D i
  have on (b q : V) : (⟨b,q⟩ₖ : V) ∈ row ↔ ∃ p ∈ P, (⟨p,q⟩ₖ : V) ∈ D ∧ b = checkName one (value p i) := by
    change (⟨b,q⟩ₖ : V) ∈ range (parameterGraph _ _ D i) ↔ _
    rw [mem_range_iff]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨xd,eq⟩ := (parameterGraph_apply _ _ _ _ _ _).mp hx
      obtain ⟨p,hp,t,_,rfl⟩ := mem_prod_iff.mp (sub x xd)
      have e : b = checkName one (value p i) ∧ q = t := by
        simpa only [weightedEntry,kpair.π₁_kpair,kpair.π₂_kpair] using kpair_inj eq
      exact ⟨p,hp,e.2.symm ▸ xd,e.1⟩
    · rintro ⟨p,_,hit,rfl⟩
      exact ⟨⟨p,q⟩ₖ,(parameterGraph_apply _ _ _ _ _ _).mpr ⟨hit,by simp only [weightedEntry,kpair.π₁_kpair,kpair.π₂_kpair]⟩⟩
  change z ∈ N.val row ↔ _
  rw [N.members]
  constructor
  · rintro ⟨b,q,raw,selected,rfl⟩
    obtain ⟨p,hp,pair,rfl⟩ := (on b q).mp raw
    obtain ⟨_,_,below,decides⟩ := (entry p q).mp pair
    exact ⟨H.weakens selected guardIn below,p,hp,(generic_below_truth tr rf H (.mem 0 1 : Formula 2) ![checkName one p,family]).mpr ⟨q,selected,decides⟩,rfl⟩
  · rintro ⟨gGuard,p,hp,hit,rfl⟩
    obtain ⟨q,gq,decides⟩ := (generic_below_truth tr rf H (.mem 0 1 : Formula 2) ![checkName one p,family]).mp hit
    obtain ⟨t,gt,tq,tGuard⟩ := H.directed gq gGuard
    have smaller : ForcesBelow Q oq t (.mem 0 1 : Formula 2) ![checkName one p,family] :=
      fun u hu ut => decides u hu (tr u hu t (H.condition _ gt) q (H.condition _ gq) ut tq)
    exact ⟨_,t,(on _ t).mpr ⟨p,hp,(entry p t).mpr ⟨hp,H.condition _ gt,tGuard,smaller⟩,rfl⟩,gt,rfl⟩

/-- A prefix sequence of checked threads indexes a sequence of evaluated
row names in a larger generic model. The two domain changes use the
intermediate embedding and the checked ground column. -/
theorem evaluate_prefix_column {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (G : GroundGeneric Q (Refines oq)) (inside : one ∈ Q) (top : ∀ p ∈ Q, Refines oq p one)
    (e : MembershipEndEmbedding M (GenericExtension tr G rf)) (k : MembershipEndEmbedding V M)
    (agrees : ∀ x : V, e.toEmbedding (k.toEmbedding x) = check tr G rf one x)
    {α s : M} {T B c : V} (fn : s ∈ k.toEmbedding T ^ α) (column : c ∈ B ^ T) :
    letI := generic_extension_zf tr G rf inside top
    let N := genericNameModel tr G rf
    ∃ g ∈ (N.val (B ×ˢ Q)) ^ e.toEmbedding α, ∀ u v : GenericExtension tr G rf,
      (⟨u,v⟩ₖ : GenericExtension tr G rf) ∈ g ↔
        ∃ a ∈ α, ∃ p ∈ T, ∃ b ∈ B, u = e.toEmbedding a ∧ v = N.val b ∧
          (⟨a,k.toEmbedding p⟩ₖ : M) ∈ s ∧ (⟨p,b⟩ₖ : V) ∈ c := by
  letI := generic_extension_zf tr G rf inside top
  let j := checkEmbedding tr G rf inside top
  let N := genericNameModel tr G rf
  have lift : e.toEmbedding s ∈ j.toEmbedding T ^ e.toEmbedding α := by
    have moved := e.map_function fn
    rw [agrees] at moved
    exact moved
  have cb := j.map_function column
  obtain ⟨g,gf,_,read⟩ := evaluation_graph_values tr G rf inside top B
  have joined := compose_function (compose_function lift cb) gf
  refine ⟨_,joined,fun u v => ?_⟩
  constructor
  · intro hit
    obtain ⟨q,left,right⟩ := kpair_mem_compose_iff.mp hit
    obtain ⟨t,atThread,inColumn⟩ := kpair_mem_compose_iff.mp left
    obtain ⟨a,ha,rfl⟩ := (e.mem_image _ α).mp (mem_of_mem_functions lift atThread).1
    obtain ⟨p,hp,rfl⟩ := (j.mem_image _ T).mp (mem_of_mem_functions lift atThread).2
    obtain ⟨b,hb,rfl⟩ := (j.mem_image _ B).mp (mem_of_mem_functions cb inColumn).2
    have eq := IsFunction.unique (hf := IsFunction.of_mem gf) right (read b hb)
    have thread : (⟨e.toEmbedding a,e.toEmbedding (k.toEmbedding p)⟩ₖ : GenericExtension tr G rf) ∈
        e.toEmbedding s := by rw [agrees]; exact atThread
    exact ⟨a,ha,p,hp,b,hb,rfl,eq,(e.edge_iff s a _).mp thread,(j.edge_iff c p b).mp inColumn⟩
  · rintro ⟨a,ha,p,hp,b,hb,rfl,rfl,entry,hit⟩
    have thread := (e.edge_iff s a _).mpr entry
    rw [agrees] at thread
    have row := (j.edge_iff c p b).mpr hit
    exact kpair_mem_compose_iff.mpr ⟨j.toEmbedding b,
      kpair_mem_compose_iff.mpr ⟨j.toEmbedding p,thread,row⟩,read b hb⟩

end OpenTuring.SetTheory.Forcing.Iteration
