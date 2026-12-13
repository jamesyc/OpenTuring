module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankCertificates
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankLanguage
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankTables
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankTruth

@[expose] public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)

open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines mem_cumulativeLevel cumulativeLevel_covers)
open InverseReflection (edge_defines tripleDef triple_defines ball_bound bex_bound imp_bound edge_bounded triple_bounded)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def ExactTable (S Q o R : V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ p ∈ Q,
    PairEntry R x y p ↔ EqualityStep Q o (PairEntry R) x y p

def exactTableDef : SetTheorySemisentence 4 :=
  “S Q o R. ∀ x ∈ S, ∀ y ∈ S, ∀ p ∈ Q, !tripleDef R x y p ↔
    (!forwardDef S Q o R x y p ∧ !backwardDef S Q o R x y p)”

theorem exactTable_eval {S Q o R : V} (tr : IsTransitive S) :
    exactTableDef.Evalb ![S,Q,o,R] ↔ ExactTable S Q o R := by
  have step (x y p : V) (hx : x ∈ S) (hy : y ∈ S) :
      (forwardDef.Evalb ![S,Q,o,R,x,y,p] ∧ backwardDef.Evalb ![S,Q,o,R,x,y,p]) ↔
        EqualityStep Q o (PairEntry R) x y p := by
    exact and_congr
      (by simpa [forwardDef,Refines,PairEntry,edge_defines.iff,triple_defines.iff,Matrix.comp_vecCons',Function.comp_def,
        Matrix.vec_single_eq_const] using (bounded_match (P := PairEntry R) (p := p) (Q := Q) (order := o) tr hx hy))
      (by simpa [backwardDef,Refines,PairEntry,edge_defines.iff,triple_defines.iff,Matrix.comp_vecCons',Function.comp_def,
        Matrix.vec_single_eq_const] using (bounded_match (P := fun b a t => PairEntry R a b t) (p := p) (Q := Q) (order := o) tr hy hx))
  have read : exactTableDef.Evalb ![S,Q,o,R] ↔
      ∀ x ∈ S, ∀ y ∈ S, ∀ p ∈ Q, PairEntry R x y p ↔
        (forwardDef.Evalb ![S,Q,o,R,x,y,p] ∧ backwardDef.Evalb ![S,Q,o,R,x,y,p]) := by
    simp [exactTableDef,PairEntry,triple_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  refine read.trans ⟨fun h x hx y hy p hp => (h x hx y hy p hp).trans (step x y p hx hy),?_⟩
  intro h x hx y hy p hp
  exact (h x hx y hy p hp).trans (step x y p hx hy).symm

theorem exactTable_bounded : ℬ[∈, ℒₛₑₜ].Closure exactTableDef := by
  have edge := edge_bounded
  have triple := triple_bounded
  have fw : ℬ[∈, ℒₛₑₜ].Closure forwardDef := by
    unfold forwardDef
    repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
      apply imp_bound | apply Bounding.Closure.and
  have bw : ℬ[∈, ℒₛₑₜ].Closure backwardDef := by
    unfold backwardDef
    repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
      apply imp_bound | apply Bounding.Closure.and
  unfold exactTableDef
  repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
    apply imp_bound | apply Bounding.Closure.and


theorem exactTable_exists (S Q o : V) (tr : IsTransitive S) : ∃ R, ExactTable S Q o R := by
  let body (z : V) := ForcesEqual Q o (kpair.π₂ z) (kpair.π₁ (kpair.π₁ z)) (kpair.π₂ (kpair.π₁ z))
  have defined : ℒₛₑₜ-predicate[V] body := by
    have := force_rel Q o
    unfold body
    exact DefinableRel₃.comp (P := fun x y p : V => ForcesEqual Q o p x y)
      (DefinableFunction₁.comp (F := kpair.π₁) (DefinableFunction₁.comp (F := kpair.π₁) (DefinableFunction.projection 0)))
      (DefinableFunction₁.comp (F := kpair.π₂) (DefinableFunction₁.comp (F := kpair.π₁) (DefinableFunction.projection 0)))
      (DefinableFunction₁.comp (F := kpair.π₂) (DefinableFunction.projection 0))
  let R := sep ((S ×ˢ S) ×ˢ Q) body defined
  have atR (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (p : V) (hp : p ∈ Q) :
      PairEntry R x y p ↔ ForcesEqual Q o p x y := by
    simp [R,body,PairEntry,mem_sep_iff,kpair_mem_iff,hx,hy,hp]
  refine ⟨R,fun x hx y hy p hp => (atR x hx y hy p hp).trans ?_⟩
  rw [force_equal_iff, and_iff_right hp]
  exact ⟨EqualityStep.restrict_to_transitive tr hx hy (fun a ha b hb t ht => (atR a ha b hb t ht).mpr),
    EqualityStep.restrict_to_transitive tr hx hy (fun a ha b hb t ht => (atR a ha b hb t ht).mp)⟩

/-- There is only one exact table on each bounding domain. At every
recursion step the first name is replaced by one of its children. -/
theorem exactTable_correct {S Q o R : V} (tr : IsTransitive S) (exactR : ExactTable S Q o R) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ p ∈ Q, PairEntry R x y p ↔ ForcesEqual Q o p x y := by
  let agrees (x : V) := x ∈ S → ∀ y ∈ S, ∀ p ∈ Q, PairEntry R x y p ↔ ForcesEqual Q o p x y
  have agreesDef : ℒₛₑₜ-predicate[V] agrees := by
    letI := force_rel Q o
    have entry : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => PairEntry R (v 2) (v 1) (v 0)) := by
      unfold PairEntry
      definability
    have force : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => ForcesEqual Q o (v 0) (v 2) (v 1)) :=
      DefinableRel₃.comp (P := fun x y p : V => ForcesEqual Q o p x y) (DefinableFunction.projection 2)
        (DefinableFunction.projection 1) (DefinableFunction.projection 0)
    have test : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => ∀ p ∈ Q,
        PairEntry R (v 1) (v 0) p ↔ ForcesEqual Q o p (v 1) (v 0)) :=
      Definable.all (Definable.imp (by definability) (Definable.biconditional entry force))
    have testY : (ℒₛₑₜ).Definable (fun v : Fin 1 → V => ∀ y ∈ S, ∀ p ∈ Q,
        PairEntry R (v 0) y p ↔ ForcesEqual Q o p (v 0) y) :=
      Definable.all (Definable.imp (by definability) test)
    exact Definable.imp (by definability) testY
  let small (α : V) := ∀ x ∈ cumulativeLevel α, agrees x
  have smDef : ℒₛₑₜ-predicate[V] small := by
    letI := (cumulativeLevel_defines (V := V)).to_definable
    letI := agreesDef
    have inRank : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => v 0 ∈ cumulativeLevel (v 1)) := by definability
    exact Definable.all (Definable.imp inRank (DefinablePred.comp (P := agrees) (DefinableFunction.projection 0)))
  have all : ∀ α : Ordinal V, small α.val := by
    apply transfinite_induction small smDef
    intro α ih x hx xS y yS p hp
    obtain ⟨β,hβ,xb⟩ := (mem_cumulativeLevel α).mp hx
    let b := (α.ordinal.of_mem hβ).toOrdinal
    have agreeChild (a u : V) (entry : NameEntry Q x a u) (z : V) (zS : z ∈ S) (q : V) (hq : q ∈ Q) :
        PairEntry R a z q ↔ ForcesEqual Q o q a z := by
      have aS := (pair_components_in tr (tr.transitive x xS _ entry.2)).1
      have ab := (pair_components_in (OpenTuring.SetTheory.Rank.level_transitive b) (xb _ entry.2)).1
      exact ih b hβ a ab aS z zS q hq
    rw [exactR x xS y yS p hp,force_equal_iff,and_iff_right hp]
    constructor
    · rintro ⟨fw,bw⟩
      constructor
      · intro a u au q hq qp qu
        obtain ⟨t,ht,tq,z,v,zv,tv,look⟩ := fw a u au q hq qp qu
        exact ⟨t,ht,tq,z,v,zv,tv,(agreeChild a u au z (pair_components_in tr (tr.transitive y yS _ zv.2)).1 t ht).mp look⟩
      · intro z v zv q hq qp qv
        obtain ⟨t,ht,tq,a,u,au,tu,look⟩ := bw z v zv q hq qp qv
        exact ⟨t,ht,tq,a,u,au,tu,(agreeChild a u au z (pair_components_in tr (tr.transitive y yS _ zv.2)).1 t ht).mp look⟩
    · rintro ⟨fw,bw⟩
      constructor
      · intro a u au q hq qp qu
        obtain ⟨t,ht,tq,z,v,zv,tv,look⟩ := fw a u au q hq qp qu
        exact ⟨t,ht,tq,z,v,zv,tv,(agreeChild a u au z (pair_components_in tr (tr.transitive y yS _ zv.2)).1 t ht).mpr look⟩
      · intro z v zv q hq qp qv
        obtain ⟨t,ht,tq,a,u,au,tu,look⟩ := bw z v zv q hq qp qv
        exact ⟨t,ht,tq,a,u,au,tu,(agreeChild a u au z (pair_components_in tr (tr.transitive y yS _ zv.2)).1 t ht).mpr look⟩
  intro x hx y hy p hp
  obtain ⟨α,hα⟩ := cumulativeLevel_covers x
  exact all α x hα hx y hy p hp

def HoldsWith (S Q o R p : V) {n : Nat} (φ : Formula n) (v : Fin n → V) : Prop :=
  (translate φ).Evalb (S :> ({R} : V) :> Q :> o :> p :> v)

/-- A transitive stage may lack the full certificate powerset. Its
single exact comparison table suffices for the same forcing semantics. -/
theorem holdsWith_iff {S Q o R : V} (tr : IsTransitive S) (table : ExactTable S Q o R)
    {n : Nat} (φ : Formula n) (v : Fin n → V) (inside : ∀ i, v i ∈ S) {p : V} (hp : p ∈ Q) :
    HoldsWith S Q o R p φ v ↔ Holds S Q o p φ v := by
  have complete := exactTable_correct tr table
  have cert : certificateDef.Evalb ![S,Q,o,R] :=
    (certificate_eval tr Q o R).mpr (fun x hx y hy p hp => (table x hx y hy p hp).mp)
  induction φ generalizing p with
  | eq i j =>
    rw [holds_eq tr v inside i j]
    let x := v i
    let y := v j
    have h := atom_eval equalDef S ({R} : V) Q o p v i j
    change HoldsWith S Q o R p (.eq i j) v ↔ _
    change ((Rew.embSubsts (slots i j)) ▹ equalDef).Evalb (S :> ({R} : V) :> Q :> o :> p :> v) ↔ _
    rw [h]
    have read : equalDef.Evalb ![S,({R} : V),Q,o,p,x,y] ↔ PairEntry R x y p ∧ certificateDef.Evalb ![S,Q,o,R] := by
      simp [equalDef,PairEntry,triple_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
    exact read.trans ((and_iff_left cert).trans (complete x (inside i) y (inside j) p hp))
  | mem i j =>
    rw [holds_mem tr v inside i j]
    let x := v i
    let y := v j
    have h := atom_eval memberDef S ({R} : V) Q o p v i j
    change ((Rew.embSubsts (slots i j)) ▹ memberDef).Evalb (S :> ({R} : V) :> Q :> o :> p :> v) ↔ _
    rw [h]
    have read : memberDef.Evalb ![S,({R} : V),Q,o,p,x,y] ↔
        p ∈ Q ∧ certificateDef.Evalb ![S,Q,o,R] ∧
        ∀ q ∈ Q, Refines o q p → ∃ t ∈ Q, Refines o t q ∧ ∃ b ∈ S, ∃ k ∈ Q,
          (⟨b,k⟩ₖ : V) ∈ y ∧ Refines o t k ∧ PairEntry R x b t := by
      simp [memberDef,Refines,PairEntry,edge_defines.iff,triple_defines.iff,
        Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
    refine read.trans ⟨fun h => ⟨h.1,fun q hq qp => ?_⟩,?_⟩
    · obtain ⟨t,ht,tq,b,hb,k,hk,entry,tk,yes⟩ := h.2.2 q hq qp
      exact ⟨t,ht,tq,b,k,⟨hk,entry⟩,tk,(complete x (inside i) b hb t ht).mp yes⟩
    · rintro ⟨valid,holds⟩
      refine ⟨valid,cert,fun q hq qp => ?_⟩
      obtain ⟨t,ht,tq,b,k,entry,tk,yes⟩ := holds q hq qp
      have bS := (pair_components_in tr (tr.transitive y (inside j) _ entry.2)).1
      exact ⟨t,ht,tq,b,bS,k,entry.1,entry.2,tk,(complete x (inside i) b bS t ht).mpr yes⟩
  | bot => simp [HoldsWith,Holds,translate]
  | imp a b ia ib =>
    have read : HoldsWith S Q o R p (.imp a b) v ↔ ∀ q ∈ Q, Refines o q p →
        HoldsWith S Q o R q a v → HoldsWith S Q o R q b v := by
      simp [HoldsWith,translate,edge_defines.iff,Refines,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
    rw [read,holds_imp]
    constructor
    · intro l q hq qp h
      exact (ib v inside hq).mp (l q hq qp ((ia v inside hq).mpr h))
    · intro l q hq qp h
      exact (ib v inside hq).mpr (l q hq qp ((ia v inside hq).mp h))
  | ex a ih =>
    have read : HoldsWith S Q o R p (.ex a) v ↔ ∀ q ∈ Q, Refines o q p →
        ∃ r ∈ Q, Refines o r q ∧ ∃ x ∈ S, HoldsWith S Q o R r a (x :> v) := by
      simp [HoldsWith,translate,edge_defines.iff,Refines,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
    rw [read,holds_ex]
    constructor
    · intro l q hq qp
      obtain ⟨r,hr,rq,x,hx,yes⟩ := l q hq qp
      exact ⟨r,hr,rq,x,hx,(ih (x :> v) (Fin.cases hx inside) hr).mp yes⟩
    · intro l q hq qp
      obtain ⟨r,hr,rq,x,hx,yes⟩ := l q hq qp
      exact ⟨r,hr,rq,x,hx,(ih (x :> v) (Fin.cases hx inside) hr).mpr yes⟩

end OpenTuring.SetTheory.Forcing.RankForcing
