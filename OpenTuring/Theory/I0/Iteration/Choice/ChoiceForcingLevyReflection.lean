module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLevyRank
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOrderReflection

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open InverseReflection (edgeDef pairDef edge_defines pair_defines edge_bounded pair_bounded bex_bound ball_bound imp_bound bounded_set_absolute)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel)
open OpenTuring.SetTheory.Graphs
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def levyWitness : SetTheorySemisentence 7 :=
  “p γ X D Z α f. !functionDef p D Z ∧ α ∈ γ ∧ !functionDef f α D ∧
    (∀ k ∈ D, ∃ j ∈ α, !edgeDef f j k) ∧
    ∀ k ∈ D, ∃ i ∈ γ, ∃ x ∈ X, !pairDef k i x ∧ ∀ y ∈ Z, !edgeDef p k y → y ∈ x”

private theorem levyWitness_bounded : ℬ[∈, ℒₛₑₜ].Closure levyWitness := by
  have fn := function_bounded
  have edge := edge_bounded
  have pair := pair_bounded
  unfold levyWitness
  repeat' first | (solve | apply Bounding.Closure.rew; assumption) | apply bex_bound | apply ball_bound |
    apply imp_bound | apply Bounding.Closure.and | exact Bounding.Closure.rel _ _

private def Witness (p γ X D Z α f : V) : Prop :=
  p ∈ Z ^ D ∧ α ∈ γ ∧ f ∈ D ^ α ∧
    (∀ k ∈ D, ∃ j ∈ α, (⟨j,k⟩ₖ : V) ∈ f) ∧
    ∀ k ∈ D, ∃ i ∈ γ, ∃ x ∈ X, k = (⟨i,x⟩ₖ : V) ∧ ∀ y ∈ Z, (⟨k,y⟩ₖ : V) ∈ p → y ∈ x

private theorem witness_read (v : Fin 7 → V) : levyWitness.Evalb v ↔ Witness (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  simp [levyWitness,Witness,function_defines.iff,pair_defines.iff,edge_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem condition_of_witness {p γ X D Z α f : V} (h : Witness p γ X D Z α f) : p ∈ levy γ X := by
  obtain ⟨pf,hα,ff,onto,keys⟩ := h
  have dom := domain_eq_of_mem_function pf
  apply mem_levy.mpr
  refine ⟨?_,IsFunction.of_mem pf,dom.symm ▸ ⟨α,hα,f,ff,subset_antisymm (range_subset_of_mem_function ff)
    (fun k hk => by obtain ⟨j,_,hit⟩ := onto k hk; exact mem_range_of_kpair_mem hit)⟩,?_⟩
  · intro z hz
    obtain ⟨k,hk,y,hy,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function pf z hz)
    obtain ⟨i,hi,x,hx,rfl,law⟩ := keys k hk
    exact mem_prod_iff.mpr ⟨_,mem_prod_iff.mpr ⟨i,hi,x,hx,rfl⟩,y,mem_sUnion_iff.mpr ⟨x,hx,law y hy hz⟩,rfl⟩
  · intro i x y hit
    obtain ⟨hk,hy⟩ := mem_of_mem_functions pf hit
    obtain ⟨j,_,a,_,eq,law⟩ := keys _ hk
    exact (kpair_inj eq).2.symm ▸ law y hy hit

private theorem witnesses_in_rank (θ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed θ)
    {p γ X : V} (hp : p ∈ cumulativeLevel θ.val) (hg : γ ∈ cumulativeLevel θ.val)
    (h : p ∈ levy γ X) :
    ∃ D ∈ cumulativeLevel θ.val, ∃ Z ∈ cumulativeLevel θ.val, ∃ α ∈ cumulativeLevel θ.val,
      ∃ f ∈ cumulativeLevel θ.val, Witness p γ X D Z α f := by
  obtain ⟨typed,fp,⟨α,hα,f,ff,onto⟩,legal⟩ := mem_levy.mp h
  letI := fp
  obtain ⟨b,hb,small⟩ := (mem_cumulativeLevel θ).mp hp
  have parts {x y : V} (hit : (⟨x,y⟩ₖ : V) ∈ p) := pair_components_in (OpenTuring.SetTheory.Rank.level_transitive (θ.ordinal.of_mem hb).toOrdinal) (small _ hit)
  have dIn : domain p ∈ cumulativeLevel θ.val := (mem_cumulativeLevel θ).mpr ⟨b,hb,fun x hx => by
    obtain ⟨y,hit⟩ := mem_domain_iff.mp hx
    exact (parts hit).1⟩
  have zIn : range p ∈ cumulativeLevel θ.val := (mem_cumulativeLevel θ).mpr ⟨b,hb,fun y hy => by
    obtain ⟨x,hit⟩ := mem_range_iff.mp hy
    exact (parts hit).2⟩
  have aIn := (OpenTuring.SetTheory.Rank.level_transitive θ).transitive γ hg α hα
  obtain ⟨c,hc,bound⟩ := (mem_cumulativeLevel θ).mp (product_in_limit θ closed aIn dIn)
  refine ⟨_,dIn,_,zIn,α,aIn,f,(mem_cumulativeLevel θ).mpr ⟨c,hc,subset_trans (subset_prod_of_mem_function ff) bound⟩,
    IsFunction.mem_function p,hα,ff,?_,?_⟩
  · intro k hk
    obtain ⟨j,hit⟩ := mem_range_iff.mp (onto.symm ▸ hk)
    exact ⟨j,(mem_of_mem_functions ff hit).1,hit⟩
  · intro k hk
    obtain ⟨y,hit⟩ := mem_domain_iff.mp hk
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod_iff.mp (kpair_mem_iff.mp (typed _ hit)).1
    exact ⟨i,hi,x,hx,rfl,fun y _ h => legal i x y h⟩

private def conditionExpr : SetTheorySemisentence 3 :=
  “p γ X. ∃ D Z α f, !levyWitness p γ X D Z α f”

private theorem condition_in_stage (θ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed θ)
    (v : Fin 3 → Domain (fun x y : V => x ∈ y) (cumulativeLevel θ.val)) :
    conditionExpr.Evalb v ↔ (v 0).val ∈ levy (v 1).val (v 2).val := by
  let Pt := Domain (fun x y : V => x ∈ y) (cumulativeLevel θ.val)
  have raw : conditionExpr.Evalb v ↔ ∃ D Z α f : Pt, levyWitness.Evalb ![v 0,v 1,v 2,D,Z,α,f] := by
    simp [conditionExpr,Pt,Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Matrix.vec_single_eq_const,Function.comp_def,-Subtype.exists]
  have reads (D Z α f : Pt) := (bounded_set_absolute (OpenTuring.SetTheory.Rank.level_transitive θ) levyWitness_bounded ![v 0,v 1,v 2,D,Z,α,f]).trans (witness_read _)
  rw [raw]
  constructor
  · rintro ⟨D,Z,α,f,h⟩
    exact condition_of_witness ((reads D Z α f).mp h)
  · intro hp
    obtain ⟨D,hd,Z,hz,α,ha,f,hf,ok⟩ := witnesses_in_rank θ closed (v 0).property (v 1).property hp
    exact ⟨⟨D,hd⟩,⟨Z,hz⟩,⟨α,ha⟩,⟨f,hf⟩,(reads _ _ _ _).mpr ok⟩

private theorem condition_rank (θ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed θ)
    {p γ X : V} (hg : γ ∈ cumulativeLevel θ.val) (hx : X ∈ cumulativeLevel θ.val)
    (hp : p ∈ levy γ X) : p ∈ cumulativeLevel θ.val := by
  obtain ⟨d,hd,sub⟩ := (mem_cumulativeLevel θ).mp hx
  have unionIn : ⋃ˢ X ∈ cumulativeLevel θ.val := (mem_cumulativeLevel θ).mpr ⟨d,hd,fun y hy => by
    obtain ⟨x,hx,hy⟩ := mem_sUnion_iff.mp hy
    exact (OpenTuring.SetTheory.Rank.level_transitive (θ.ordinal.of_mem hd).toOrdinal).transitive x (sub _ hx) y hy⟩
  obtain ⟨c,hc,all⟩ := (mem_cumulativeLevel θ).mp (product_in_limit θ closed (product_in_limit θ closed hg hx) unionIn)
  exact (mem_cumulativeLevel θ).mpr ⟨c,hc,subset_trans (mem_levy.mp hp).1 all⟩

/-- The condition set reflected from Col(γ,<X) is precisely the Levy
forcing on the reflected width and coordinates. All short charts fit
inside the source and target rank segments. -/
theorem reflected_levy_conditions (b θ : Ordinal V) (bc : OpenTuring.SetTheory.Rank.SuccClosed b) (tc : OpenTuring.SetTheory.Rank.SuccClosed θ)
    (j : Domain (fun x y : V => x ∈ y) (cumulativeLevel b.val) → Domain (fun x y : V => x ∈ y) (cumulativeLevel θ.val))
    (elem : ∀ {n : Nat} (φ : OpenTuring.FirstOrder.MembershipFragment.Formula n) v,
      φ.eval (domainMem (cumulativeLevel b.val)) v ↔ φ.eval (domainMem (cumulativeLevel θ.val)) (j ∘ v))
    (P γ X : Domain (fun x y : V => x ∈ y) (cumulativeLevel b.val))
    (image : (j P).val = levy (j γ).val (j X).val) : P.val = levy γ.val X.val := by
  let φ := OpenTuring.FirstOrder.MembershipFragment.lower conditionExpr id Empty.elim
  have check (η : Ordinal V) (cl : OpenTuring.SetTheory.Rank.SuccClosed η)
      (v : Fin 3 → Domain (fun x y : V => x ∈ y) (cumulativeLevel η.val)) :
      φ.eval (domainMem (cumulativeLevel η.val)) v ↔ (v 0).val ∈ levy (v 1).val (v 2).val := by
    have lowered := OpenTuring.FirstOrder.MembershipFragment.lower_eval conditionExpr id Empty.elim v
    apply Iff.trans _ (condition_in_stage η cl v)
    simpa only [φ,Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1,OpenTuring.Theory.I0.Iteration.stage_mem] using lowered
  have actual (p : Domain (fun x y : V => x ∈ y) (cumulativeLevel b.val)) :
      p.val ∈ P.val ↔ p.val ∈ levy γ.val X.val := by
    have member : p.val ∈ P.val ↔ (j p).val ∈ (j P).val := elem (.mem 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2) ![p,P]
    rw [image] at member
    exact member.trans ((check θ tc (j ∘ ![p,γ,X])).symm.trans ((elem φ ![p,γ,X]).symm.trans (check b bc ![p,γ,X])))
  apply mem_ext_iff.mpr
  intro p
  exact ⟨fun hp => (actual ⟨p,(OpenTuring.SetTheory.Rank.level_transitive b).transitive _ P.property _ hp⟩).mp hp,
    fun hp => (actual ⟨p,condition_rank b bc γ.property X.property hp⟩).mpr hp⟩

end OpenTuring.SetTheory.Forcing.RankForcing
