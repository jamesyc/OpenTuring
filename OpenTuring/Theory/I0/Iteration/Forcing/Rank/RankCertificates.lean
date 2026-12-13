module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.SetTheory.Forcing.NameEquality
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Sentence

@[expose] public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.RankStage
open InverseReflection (edgeDef edge_defines tripleDef triple_defines)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ordered_pair_rank (α : Ordinal V) {x y : V}
    (hx : x ∈ cumulativeLevel α.val) (hy : y ∈ cumulativeLevel α.val) :
    (⟨x,y⟩ₖ : V) ∈ cumulativeLevel α.succ.succ.val := by
  rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
  intro z hz
  rcases mem_insert.mp hz with rfl | h
  · rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    exact fun w hw => mem_singleton_iff.mp hw ▸ hx
  · obtain rfl := mem_singleton_iff.mp h
    rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    exact fun w hw => (mem_insert.mp hw).elim (fun eq => eq.symm ▸ hx) (fun eq => (mem_singleton_iff.mp eq).symm ▸ hy)

/-- A comparison certificate uses two ordered pairs for each entry
and one power set to collect the entries. -/
theorem certificate_rank {S Q R : V} (α : Ordinal V) (s : S ⊆ cumulativeLevel α.val)
    (q : Q ⊆ cumulativeLevel α.val) (sub : R ⊆ (S ×ˢ S) ×ˢ Q) :
    R ∈ cumulativeLevel α.succ.succ.succ.succ.succ.val := by
  rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
  intro p hp
  obtain ⟨xy,hxy,t,ht,rfl⟩ := mem_prod_iff.mp (sub p hp)
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hxy
  exact ordered_pair_rank α.succ.succ (ordered_pair_rank α (s _ hx) (s _ hy))
    (cumulativeLevel_mono (le_trans α.lt_succ.le α.succ.lt_succ.le) _ (q _ ht))

theorem bounded_certificate {Q order S p x y : V} (tr : IsTransitive S) (hx : x ∈ S) (hy : y ∈ S) :
    ForcesEqual Q order p x y ↔ ∃ R ⊆ (S ×ˢ S) ×ˢ Q, PairEntry R x y p ∧ ComparisonCertificate Q order R := by
  constructor
  · rintro ⟨R,hit,cert⟩
    let D := (S ×ˢ S) ×ˢ Q
    let T := R ∩ D
    have entries (a b t : V) : PairEntry T a b t ↔ PairEntry R a b t ∧ a ∈ S ∧ b ∈ S ∧ t ∈ Q := by
      simp only [PairEntry,T,D,mem_inter_iff,kpair_mem_iff,and_assoc]
    refine ⟨T,fun _ z => (mem_inter_iff.mp z).2,(entries _ _ _).mpr ⟨hit,hx,hy,(cert x y p hit).1⟩,?_⟩
    intro a b t present
    obtain ⟨old,ha,hb,ht⟩ := (entries _ _ _).mp present
    exact ⟨ht,EqualityStep.restrict_to_transitive tr ha hb (fun c hc d hd r hr cd => (entries _ _ _).mpr ⟨cd,hc,hd,hr⟩)
      (cert a b t old).2⟩
  · rintro ⟨R,_,hit,cert⟩
    exact ⟨R,hit,cert⟩

/-- The forward comparison checks only potential children in the
transitive name pool and potential conditions in the forcing set. -/
def forwardDef : SetTheorySemisentence 7 :=
  “S Q order R x y p. ∀ a ∈ S, ∀ u ∈ Q, !edgeDef x a u → ∀ q ∈ Q,
    !edgeDef order q p → !edgeDef order q u → ∃ t ∈ Q,
    !edgeDef order t q ∧ ∃ b ∈ S, ∃ v ∈ Q,
      !edgeDef y b v ∧ !edgeDef order t v ∧ !tripleDef R a b t”

def backwardDef : SetTheorySemisentence 7 :=
  “S Q order R x y p. ∀ b ∈ S, ∀ v ∈ Q, !edgeDef y b v → ∀ q ∈ Q,
    !edgeDef order q p → !edgeDef order q v → ∃ t ∈ Q,
    !edgeDef order t q ∧ ∃ a ∈ S, ∃ u ∈ Q,
      !edgeDef x a u ∧ !edgeDef order t u ∧ !tripleDef R a b t”

def certificateDef : SetTheorySemisentence 4 :=
  “S Q ord R. ∀ x ∈ S, ∀ y ∈ S, ∀ p ∈ Q, !tripleDef R x y p →
    !forwardDef S Q ord R x y p ∧ !backwardDef S Q ord R x y p”

theorem bounded_match {S Q order : V} {P : V → V → V → Prop} {x y p : V}
    (tr : IsTransitive S) (hx : x ∈ S) (hy : y ∈ S) :
    (∀ a ∈ S, ∀ u ∈ Q, (⟨a,u⟩ₖ : V) ∈ x → ∀ q ∈ Q, Refines order q p → Refines order q u →
      ∃ t ∈ Q, Refines order t q ∧ ∃ b ∈ S, ∃ v ∈ Q, (⟨b,v⟩ₖ : V) ∈ y ∧ Refines order t v ∧ P a b t) ↔
      MatchChildren Q order P x y p := by
  constructor
  · intro h a u entry q hq qp qu
    obtain ⟨t,ht,tq,b,_,v,hv,z,tv,ab⟩ := h a (pair_components_in tr (tr.transitive x hx _ entry.2)).1 u entry.1 entry.2 q hq qp qu
    exact ⟨t,ht,tq,b,v,⟨hv,z⟩,tv,ab⟩
  · intro h a _ u hu au q hq qp qu
    obtain ⟨t,ht,tq,b,v,bv,tv,ab⟩ := h a u ⟨hu,au⟩ q hq qp qu
    exact ⟨t,ht,tq,b,(pair_components_in tr (tr.transitive y hy _ bv.2)).1,v,bv.1,bv.2,tv,ab⟩

theorem certificate_eval {S : V} (tr : IsTransitive S) (Q order R : V) :
    certificateDef.Evalb ![S,Q,order,R] ↔
      ∀ x ∈ S, ∀ y ∈ S, ∀ p ∈ Q, PairEntry R x y p → EqualityStep Q order (PairEntry R) x y p := by
  have forward (x y p : V) (hx : x ∈ S) (hy : y ∈ S) :
      forwardDef.Eval ![S,Q,order,R,x,y,p] Empty.elim ↔ MatchChildren Q order (PairEntry R) x y p := by
    simpa [forwardDef,Refines,PairEntry,edge_defines.iff,triple_defines.iff,Matrix.comp_vecCons',Function.comp_def,
      Matrix.vec_single_eq_const] using (bounded_match (P := PairEntry R) (p := p) (Q := Q) (order := order) tr hx hy)
  have backward (x y p : V) (hx : x ∈ S) (hy : y ∈ S) :
      backwardDef.Eval ![S,Q,order,R,x,y,p] Empty.elim ↔ MatchChildren Q order (fun b a t => PairEntry R a b t) y x p := by
    simpa [backwardDef,Refines,PairEntry,edge_defines.iff,triple_defines.iff,Matrix.comp_vecCons',Function.comp_def,
      Matrix.vec_single_eq_const] using (bounded_match (P := fun b a t => PairEntry R a b t) (p := p) (Q := Q) (order := order) tr hy hx)
  simp only [certificateDef, Semiformula.Evalb.eq_1]
  simp [triple_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,PairEntry]
  constructor
  · intro law x hx y hy p hp hit
    obtain ⟨fw,bw⟩ := law x hx y hy p hp hit
    exact ⟨(forward x y p hx hy).mp (by simpa only [Matrix.vec_single_eq_const] using fw),
      (backward x y p hx hy).mp (by simpa only [Matrix.vec_single_eq_const] using bw)⟩
  · intro law x hx y hy p hp hit
    obtain ⟨fw,bw⟩ := law x hx y hy p hp hit
    exact ⟨by simpa only [Matrix.vec_single_eq_const] using (forward x y p hx hy).mpr fw,
      by simpa only [Matrix.vec_single_eq_const] using (backward x y p hx hy).mpr bw⟩

open InverseReflection (ball_bound bex_bound imp_bound edge_bounded triple_bounded)
local macro "certificate_bounded" : tactic => `(tactic|
  repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
    apply imp_bound | apply Bounding.Closure.and | apply Bounding.Closure.or | apply Bounding.Closure.rew |
    exact Bounding.Closure.rel _ _ | exact Bounding.Closure.nrel _ _)

attribute [local irreducible] forwardDef backwardDef

theorem certificate_bounded_proof : ℬ[∈, ℒₛₑₜ].Closure certificateDef := by
  have edge := edge_bounded
  have triple := triple_bounded
  have fw : ℬ[∈, ℒₛₑₜ].Closure forwardDef := by unfold forwardDef; certificate_bounded
  have bw : ℬ[∈, ℒₛₑₜ].Closure backwardDef := by unfold backwardDef; certificate_bounded
  unfold certificateDef
  certificate_bounded

end OpenTuring.SetTheory.Forcing.RankForcing
