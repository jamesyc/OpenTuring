module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankCertificates

@[expose] public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Graphs (pair_components_in)
open InverseReflection (edgeDef edge_defines tripleDef triple_defines ball_bound bex_bound imp_bound edge_bounded triple_bounded)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def certificatePool (S Q : V) := ℘ ((S ×ˢ S) ×ˢ Q)

private theorem certificate_law {S Q order R : V} (tr : IsTransitive S) (inside : R ∈ certificatePool S Q) :
    certificateDef.Evalb ![S,Q,order,R] ↔ ComparisonCertificate Q order R := by
  rw [certificate_eval tr]
  constructor
  · intro law x y p hit
    obtain ⟨xy,hp⟩ := kpair_mem_iff.mp (mem_power_iff.mp inside _ hit)
    obtain ⟨hx,hy⟩ := kpair_mem_iff.mp xy
    exact ⟨hp,law x hx y hy p hp hit⟩
  · intro cert x _ y _ p _ h
    exact (cert x y p h).2

/-- A single bounded certificate contains all forced equalities on S.
This permits the membership test to choose its certificate before its
quantifiers over stronger conditions. -/
private theorem common_table (Q order S : V) (tr : IsTransitive S) :
    ∃ R ∈ certificatePool S Q, ComparisonCertificate Q order R ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ Q, ForcesEqual Q order t a b → PairEntry R a b t := by
  let D := (S ×ˢ S) ×ˢ Q
  let test (z : V) := ForcesEqual Q order (kpair.π₂ z) (kpair.π₁ (kpair.π₁ z)) (kpair.π₂ (kpair.π₁ z))
  have d : ℒₛₑₜ-predicate[V] test := by
    have h := force_rel Q order
    unfold test
    exact Language.DefinableRel₃.comp (P := fun x y p : V => ForcesEqual Q order p x y)
      (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0)))
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0)))
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction.projection 0))
  let R := sep D test d
  have atR (a b t : V) : PairEntry R a b t ↔ a ∈ S ∧ b ∈ S ∧ t ∈ Q ∧ ForcesEqual Q order t a b := by
    simp only [PairEntry,R,D,test,mem_sep_iff,kpair_mem_iff,kpair.π₁_kpair,kpair.π₂_kpair,and_assoc]
  have store (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) (t : V) (ht : t ∈ Q) (yes : ForcesEqual Q order t a b) :=
    (atR a b t).mpr ⟨ha,hb,ht,yes⟩
  refine ⟨R,mem_power_iff.mpr (fun _ h => (mem_sep_iff.mp h).1),fun a b t stored => ?_,store⟩
  obtain ⟨ha,hb,ht,yes⟩ := (atR a b t).mp stored
  exact ⟨ht,EqualityStep.restrict_to_transitive tr ha hb store (equal_step yes).2⟩

def equalDef : SetTheorySemisentence 7 :=
  “S P Q ord p x y. ∃ R ∈ P, !tripleDef R x y p ∧ !certificateDef S Q ord R”

def memberDef : SetTheorySemisentence 7 :=
  “S P Q ord p x y. p ∈ Q ∧ ∃ R ∈ P, !certificateDef S Q ord R ∧
    ∀ q ∈ Q, !edgeDef ord q p → ∃ t ∈ Q, !edgeDef ord t q ∧
      ∃ b ∈ S, ∃ v ∈ Q, !edgeDef y b v ∧ !edgeDef ord t v ∧ !tripleDef R x b t”

theorem equal_eval {S Q order p x y : V} (tr : IsTransitive S) (hx : x ∈ S) (hy : y ∈ S) :
    equalDef.Evalb ![S,certificatePool S Q,Q,order,p,x,y] ↔ ForcesEqual Q order p x y := by
  have shape : equalDef.Evalb ![S,certificatePool S Q,Q,order,p,x,y] ↔
      ∃ R ∈ certificatePool S Q, PairEntry R x y p ∧ certificateDef.Evalb ![S,Q,order,R] := by
    simp [equalDef,triple_defines.iff,PairEntry,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  apply shape.trans
  constructor
  · rintro ⟨R,inside,hit,cert⟩
    exact ⟨R,hit,(certificate_law tr inside).mp cert⟩
  · intro yes
    obtain ⟨R,sub,hit,cert⟩ := (bounded_certificate tr hx hy).mp yes
    exact ⟨R,mem_power_iff.mpr sub,hit,(certificate_law tr (mem_power_iff.mpr sub)).mpr cert⟩

theorem member_eval {S Q order p x y : V} (tr : IsTransitive S) (hx : x ∈ S) (hy : y ∈ S) :
    memberDef.Evalb ![S,certificatePool S Q,Q,order,p,x,y] ↔ ForcesMember Q order p x y := by
  let test (R : V) := ∀ q ∈ Q, Refines order q p → ∃ t ∈ Q, Refines order t q ∧
    ∃ b ∈ S, ∃ v ∈ Q, (⟨b,v⟩ₖ : V) ∈ y ∧ Refines order t v ∧ PairEntry R x b t
  have shape : memberDef.Evalb ![S,certificatePool S Q,Q,order,p,x,y] ↔
      p ∈ Q ∧ ∃ R ∈ certificatePool S Q, certificateDef.Evalb ![S,Q,order,R] ∧ test R := by
    simp [memberDef,test,Refines,PairEntry,edge_defines.iff,triple_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  rw [shape]
  constructor
  · rintro ⟨hp,R,inside,cert,accept⟩
    refine ⟨hp,fun q hq qp => ?_⟩
    obtain ⟨t,ht,tq,b,_,v,hv,entry,tv,eq⟩ := accept q hq qp
    exact ⟨t,ht,tq,b,v,⟨hv,entry⟩,tv,R,eq,(certificate_law tr inside).mp cert⟩
  · rintro ⟨hp,accept⟩
    obtain ⟨R,inside,cert,store⟩ := common_table Q order S tr
    refine ⟨hp,R,inside,(certificate_law tr inside).mpr cert,fun q hq qp => ?_⟩
    obtain ⟨t,ht,tq,b,v,entry,tv,eq⟩ := accept q hq qp
    have hb := (pair_components_in tr (tr.transitive y hy _ entry.2)).1
    exact ⟨t,ht,tq,b,hb,v,entry.1,entry.2,tv,store x hx b hb t ht eq⟩

local macro "atom_bounded" : tactic => `(tactic|
  repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
    apply imp_bound | apply Bounding.Closure.and | apply Bounding.Closure.or | apply Bounding.Closure.rew |
    exact Bounding.Closure.rel _ _ | exact Bounding.Closure.nrel _ _)

theorem equal_bounded : ℬ[∈, ℒₛₑₜ].Closure equalDef := by
  have t := triple_bounded
  have c := certificate_bounded_proof
  unfold equalDef
  atom_bounded

theorem member_bounded : ℬ[∈, ℒₛₑₜ].Closure memberDef := by
  have t := triple_bounded
  have e := edge_bounded
  have c := certificate_bounded_proof
  unfold memberDef
  atom_bounded

end OpenTuring.SetTheory.Forcing.RankForcing
