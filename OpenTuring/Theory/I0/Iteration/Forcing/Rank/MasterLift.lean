module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingGlobalRankLift
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterFamily

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory


open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair assignments mem_universe)

open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def activeChildFormula : SetTheorySemisentence 3 :=
  “F y x. ∃ p ∈ F, ∃ pair, !kpair.dfn pair y p ∧ pair ∈ x”

private theorem activeChild_formula_defines : ℒₛₑₜ-relation₃[V] ActiveChild via activeChildFormula :=
  .mk fun v => by simp [activeChildFormula,ActiveChild,kpair.defined.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private def readsNamesFormula : SetTheorySemisentence 3 :=
  “F W g. !IsFunction.dfn g ∧ !domain.dfn W g ∧
    ∀ x ∈ W, ∃ y, !value.dfn y g x ∧
      ∀ z, z ∈ y ↔ ∃ a, !activeChildFormula F a x ∧ !value.dfn z g a”

private theorem readsNames_formula_defines : ℒₛₑₜ-relation₃[V] ReadsNames via readsNamesFormula :=
  .mk fun v => by simp [readsNamesFormula,ReadsNames,activeChild_formula_defines.iff,
    IsFunction.defined.iff,domain.defined.iff,value.defined.iff,eq_comm (a := domain _),
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

def nameValueDef : SetTheorySemisentence 3 :=
  “z F x. ∃ W g, !IsTransitive.dfn W ∧ x ∈ W ∧ !readsNamesFormula F W g ∧ !value.dfn z g x”

theorem nameValue_defines : ℒₛₑₜ-function₂[V] nameValue via nameValueDef :=
  .mk fun v => by simp [nameValueDef,Valued,nameValue_iff,readsNames_formula_defines.iff,
    IsTransitive.defined.iff,value.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

@[expose] def IsProjectedFilter (F Q order π H : V) : Prop :=
  ∀ z, z ∈ H ↔ z ∈ Q ∧ ∃ p ∈ F, ∃ q, (⟨p,q⟩ₖ : V) ∈ π ∧ Refines order q z

def projectedFilterDef : SetTheorySemisentence 5 :=
  “F Q o pr H. ∀ z, z ∈ H ↔ z ∈ Q ∧ ∃ p ∈ F, ∃ q, ∃ pair next,
    !kpair.dfn pair p q ∧ !kpair.dfn next q z ∧ pair ∈ pr ∧ next ∈ o”

private theorem projectedFilter_defines :
    Defined (fun a : Fin 5 → V => IsProjectedFilter (a 0) (a 1) (a 2) (a 3) (a 4)) projectedFilterDef :=
  .mk fun v => by simp [projectedFilterDef,IsProjectedFilter,Refines,kpair.defined.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

noncomputable def projectedFilterValue (F Q order π : V) : V :=
  sep Q (fun z => ∃ p ∈ F, ∃ q, (⟨p,q⟩ₖ : V) ∈ π ∧ Refines order q z) (by unfold Refines; definability)

theorem projectedFilterValue_reads (F Q order π : V) :
    IsProjectedFilter F Q order π (projectedFilterValue F Q order π) :=
  fun _ => mem_sep_iff

def projectedFilterValueDef : SetTheorySemisentence 5 := “out F Q o pr. !projectedFilterDef F Q o pr out”

theorem projectedFilterValue_defines : ℒₛₑₜ-function₄[V] projectedFilterValue via projectedFilterValueDef := by
  refine .mk fun v => ?_
  have eq : v 0 = projectedFilterValue (v 1) (v 2) (v 3) (v 4) ↔
      IsProjectedFilter (v 1) (v 2) (v 3) (v 4) (v 0) :=
    ⟨fun h => h.symm ▸ projectedFilterValue_reads _ _ _ _,fun h =>
      mem_ext_iff.mpr fun z => (h z).trans ((projectedFilterValue_reads _ _ _ _ z).symm)⟩
  simpa [projectedFilterValueDef,projectedFilter_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const] using eq.symm

theorem checked_projectedFilter {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (j : MembershipEndEmbedding V W) {P Q order π : V} (fn : π ∈ Q ^ P)
    {active projected : V → Prop} (inside : ∀ p, active p → p ∈ P)
    (projects : ∀ q, projected q ↔ q ∈ Q ∧ ∃ p, active p ∧ Refines order (value π p) q)
    {F H : W} (full : ∀ x, x ∈ F ↔ ∃ p, active p ∧ x = j.toEmbedding p)
    (prefixRead : ∀ x, x ∈ H ↔ ∃ q, projected q ∧ x = j.toEmbedding q) :
    IsProjectedFilter F (j.toEmbedding Q) (j.toEmbedding order) (j.toEmbedding π) H := by
  intro z
  constructor
  · intro hz
    obtain ⟨q,hq,rfl⟩ := (prefixRead _).mp hz
    obtain ⟨inQ,p,hp,pq⟩ := (projects q).mp hq
    exact ⟨(j.mem_iff _ _).mpr inQ,_,(full _).mpr ⟨p,hp,rfl⟩,j.toEmbedding (value π p),
      (j.edge_iff π _ _).mpr (function_value_entry fn (inside p hp)),(j.edge_iff order _ _).mpr pq⟩
  · rintro ⟨inQ,x,hx,y,entry,below⟩
    obtain ⟨q,hq,rfl⟩ := (j.mem_image z Q).mp inQ
    obtain ⟨p,hp,rfl⟩ := (full x).mp hx
    have named := (j.edge_iff π p _).mpr (function_value_entry fn (inside p hp))
    have eq := IsFunction.unique (hf := IsFunction.of_mem (j.map_function fn)) entry named
    exact (prefixRead _).mpr ⟨q,(projects _).mpr ⟨hq,p,hp,(j.edge_iff order _ _).mp (eq ▸ below)⟩,rfl⟩

variable {Q order one : V}
variable (tr : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (re : ∀ p ∈ Q, Refines order p p)

theorem function_mem_assignments {D g : V} (fn : g ∈ D ^ D) : g ∈ assignments D := by
  letI := IsFunction.of_mem fn
  apply (mem_universe _ _).mpr
  constructor
  · intro p hp s hs x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
    exact (((OpenTuring.SetTheory.Coding.SetAssignments.kpair_is_pair u v s).mp hs).2 x hx).elim
      (fun eq => eq.symm ▸ hu) (fun eq => eq.symm ▸ hv)
  · intro x
    have edge := function_value_entry fn x.property
    exact ⟨_,(at_iff_mem_kpair _ _ _).mpr edge,fun _ h =>
      IsFunction.unique ((at_iff_mem_kpair _ _ _).mp h) edge⟩

end OpenTuring.SetTheory.Forcing
