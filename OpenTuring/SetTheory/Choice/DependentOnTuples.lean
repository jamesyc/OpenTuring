module
public import OpenTuring.SetTheory.Choice.CoveredSuccessors
public import OpenTuring.SetTheory.Choice.Pointed
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec
public import OpenTuring.SetTheory.Coding.TupleHistories
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

/-! Dependent choice on the finite parameter tuples of a covering carrier gives full dependent choice. -/
public section

open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.Choice
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Lift a serial relation through a surjection, then project its branch. -/
theorem PointedOn.of_surjection {C Y q : V} (dc : PointedOn C) (fn : q ∈ Y ^ C) (onto : range q = Y) :
    PointedOn Y := by
  intro r a _ start serial
  letI := IsFunction.of_mem fn
  let move (x y : V) := (⟨value q x,value q y⟩ₖ : V) ∈ r
  let R := boundedRelationGraph C C move (by unfold move; definability)
  obtain ⟨a',first⟩ := mem_range_iff.mp (onto.symm ▸ start)
  have total (x : V) (hx : x ∈ C) : ∃ y ∈ C, (⟨x,y⟩ₖ : V) ∈ R := by
    obtain ⟨b,hb,ok⟩ := serial (value q x) ((mem_of_mem_functions fn (function_value_entry fn hx)).2)
    obtain ⟨y,atY⟩ := mem_range_iff.mp (onto.symm ▸ hb)
    have hy := (mem_of_mem_functions fn atY).1
    exact ⟨y,hy,boundedRelationGraph_reads.mpr ⟨hx,hy,by simpa only [move,value_of_entry atY] using ok⟩⟩
  obtain ⟨s,sf,init,step⟩ := dc R a' (fun _ h => (mem_boundedRelationGraph.mp h).1) (mem_of_mem_functions fn first).1 total
  refine ⟨compose s q,compose_function sf fn,kpair_mem_compose_iff.mpr ⟨_,init,first⟩,fun n hn x y hx hy => ?_⟩
  obtain ⟨u,h0,e0⟩ := kpair_mem_compose_iff.mp hx
  obtain ⟨v,h1,e1⟩ := kpair_mem_compose_iff.mp hy
  simpa only [move,value_of_entry e0,value_of_entry e1] using
    (boundedRelationGraph_reads.mp (step n hn u v h0 h1)).2.2

private def walkBlueprint : NaturalNumberRec.Blueprint 3 where
  zero := “out a g u. out = a”
  succ := “out x i a g u. ∃ c p, !znth.dfn c u i ∧ !kpair.dfn p x c ∧ !value.dfn out g p”

private noncomputable def walkConstruction : NaturalNumberRec.Construction V walkBlueprint where
  zero v := v 0
  succ v i x := value (v 1) (⟨x,znth (v 2) i⟩ₖ : V)
  zero_defined := .mk fun v => by simp [walkBlueprint]
  succ_defined := .mk fun v => by
    simp [walkBlueprint, znth.defined.iff, kpair.defined.iff, value.defined.iff,
      Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private noncomputable def walk (a g u n : V) : V := walkConstruction.result ![a,g,u] n

private theorem walk_definable (a g : V) : ℒₛₑₜ-function₂[V] (walk a g) := by
  let F := fun v : Fin 4 → V => walkConstruction.result (fun i : Fin 3 => v i.succ) (v 0)
  have defined : (ℒₛₑₜ).DefinableFunction F := walkConstruction.result_defined.to_definable
  let args : Fin 4 → (Fin 2 → V) → V := ![fun v => v 1,fun _ => a,fun _ => g,fun v => v 0]
  have h := defined.substitution (f := args) (by
    intro i
    have cases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases i with rfl | rfl | rfl | rfl <;> first | exact DefinableFunction.projection _ | exact DefinableFunction.const _)
  have eq : (fun v : Fin 2 → V => walk a g (v 0) (v 1)) = fun v => F (fun i => args i v) := by
    funext v
    unfold F walk
    apply congrArg (fun q => walkConstruction.result q (v 1))
    funext i
    have cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases cases i with rfl | rfl | rfl <;> rfl
  rw [show (ℒₛₑₜ-function₂[V] (walk a g)) = (ℒₛₑₜ).DefinableFunction (fun v : Fin 2 → V => walk a g (v 0) (v 1)) from rfl,eq]
  exact h

private theorem walk_zero (a g u : V) : walk a g u 0 = a :=
  walkConstruction.result_zero ![a,g,u]

private theorem walk_succ (a g u : V) {n : V} (hn : n ∈ (ω : V)) :
    walk a g u (SetTheory.succ n) = value g (⟨walk a g u n,znth u n⟩ₖ : V) :=
  walkConstruction.result_succ ![a,g,u] hn

private theorem walk_append (a g u c : V) (seq : Seq u) (finite : lh u ∈ (ω : V)) :
    walk a g (u ⁀' c) (lh (u ⁀' c)) = value g (⟨walk a g u (lh u),c⟩ₖ : V) := by
  have defined := walk_definable a g
  have priorEq : ∀ n ∈ (ω : V), n ⊆ lh u → walk a g (u ⁀' c) n = walk a g u n := by
    apply naturalNumber_induction (fun n => n ⊆ lh u → walk a g (u ⁀' c) n = walk a g u n) (by definability)
    · intro _
      simp only [walk_zero]
    · intro n hn ih fits
      have hi := fits n (mem_succ_self n)
      have same := (seq.seqCons c).znth_eq_of_mem ((Seq.mem_seqCons_iff_of_lt hi).mpr (seq.znth hi))
      have before : n ⊆ lh u := fun x hx => fits x (mem_succ_iff.mpr (.inr hx))
      simpa only [walk_succ _ _ _ hn] using
        congrArg₂ (fun x z : V => value g (⟨x,z⟩ₖ : V)) (ih before) same
  have last := (seq.seqCons c).znth_eq_of_mem (Seq.mem_seqCons u c)
  rw [seq.lh_seqCons]
  change walkConstruction.result ![a,g,u ⁀' c] (SetTheory.succ (lh u)) = _
  rw [NaturalNumberRec.Construction.result_succ _ _ finite]
  change value g (⟨walk a g (u ⁀' c) (lh u),znth (u ⁀' c) (lh u)⟩ₖ : V) = _
  rw [priorEq _ finite (subset_refl _),last]

/-- Carrier-labelled finite walks suffice for pointed DC on every set
covered by the carrier times an ordinal. Applying restricted DC to words
keeps the ordinal indices out of the branches. -/
theorem pointed_of_tuple_choice {C : V} (dc : PointedOn (tupleUniverse C))
    (covers : ∀ Y : V, IsNonempty Y → OrdinalCover C Y) : PointedDC V := by
  intro r Y a _ start serial
  obtain ⟨g,graph,selects⟩ := (covers Y ⟨a,start⟩).serial_labels start serial
  let words := tupleUniverse C
  let endpoint (u : V) := walk a g u (lh u)
  have walks := walk_definable a g
  have endpoints : ℒₛₑₜ-function₁[V] endpoint := by unfold endpoint; definability
  have members {u : V} (hu : u ∈ words) : endpoint u ∈ Y := by
    obtain ⟨seq,finite,inside⟩ := (mem_tupleUniverse C u).mp hu
    have valid : ∀ n ∈ (ω : V), n ⊆ lh u → walk a g u n ∈ Y := by
      apply naturalNumber_induction (fun n => n ⊆ lh u → walk a g u n ∈ Y) (by definability)
      · intro _
        rwa [walk_zero]
      · intro n hn ih fits
        have before : n ⊆ lh u := fun i hi => fits i (mem_succ_iff.mpr (.inr hi))
        have label := inside _ (mem_range_of_kpair_mem (seq.znth (fits n (mem_succ_self n))))
        have arg : (⟨walk a g u n,znth u n⟩ₖ : V) ∈ Y ×ˢ C :=
          mem_prod_iff.mpr ⟨_,ih before,_,label,rfl⟩
        rw [walk_succ _ _ _ hn]
        exact (mem_of_mem_functions graph (function_value_entry graph arg)).2
    exact valid _ finite (subset_refl _)
  let e := functionGraphOver words endpoint endpoints
  have map : e ∈ Y ^ words := functionGraphOver_function _ _ _ _ fun _ => members
  let rel (u v : V) := (⟨endpoint u,endpoint v⟩ₖ : V) ∈ r
  let edges := boundedRelationGraph words words rel (by unfold rel; definability)
  have total (u : V) (hu : u ∈ words) : ∃ v ∈ words, (⟨u,v⟩ₖ : V) ∈ edges := by
    obtain ⟨seq,finite,inside⟩ := (mem_tupleUniverse C u).mp hu
    obtain ⟨c,hc,_,move⟩ := selects _ (members hu)
    have hv : u ⁀' c ∈ words := (mem_tupleUniverse C _).mpr
      ⟨seq.seqCons c,(seq.lh_seqCons c).symm ▸ ω_succ_closed finite,fun y hy => by
        obtain ⟨i,hit⟩ := mem_range_iff.mp hy
        rcases kpair_mem_seqCons_iff.mp hit with ⟨_,rfl⟩ | prior
        · exact hc
        · exact inside _ (mem_range_of_kpair_mem prior)⟩
    have known : endpoint (u ⁀' c) = value g (⟨endpoint u,c⟩ₖ : V) := walk_append a g u c seq finite
    exact ⟨_,hv,boundedRelationGraph_reads.mpr ⟨hu,hv,by simpa only [rel,known] using move⟩⟩
  have empty : (∅ : V) ∈ words := (mem_tupleUniverse C _).mpr ⟨seq_empty,by simpa only [lh_empty,zero_def] using (zero_mem_ω (V := V)),by simp⟩
  obtain ⟨s,sf,init,next⟩ := dc edges ∅ (fun _ h => (mem_boundedRelationGraph.mp h).1) empty total
  have seed : endpoint ∅ = a := by
    unfold endpoint
    rw [lh_empty]
    exact walkConstruction.result_zero ![a,g,∅]
  refine ⟨compose s e,compose_function sf map,kpair_mem_compose_iff.mpr
    ⟨_,init,(functionGraphOver_apply _ _ _ _ _).mpr ⟨empty,seed.symm⟩⟩,fun n hn x y hx hy => ?_⟩
  obtain ⟨u,hu,e0⟩ := kpair_mem_compose_iff.mp hx
  obtain ⟨v,hv,e1⟩ := kpair_mem_compose_iff.mp hy
  have legal := (boundedRelationGraph_reads.mp (next n hn u v hu hv)).2.2
  have ex := ((functionGraphOver_apply _ _ _ _ _).mp e0).2
  have ey := ((functionGraphOver_apply _ _ _ _ _).mp e1).2
  simpa only [ex,ey] using legal

end OpenTuring.SetTheory.Choice
