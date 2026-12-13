module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLevyColumn
public import OpenTuring.SetTheory.Rank.TaggingLogic

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Choice (compose_onto subset_retraction)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain At)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.FirstOrder.MembershipFragment (rename rename_eval)
open OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

private def successorTest : Formula 4 :=
  (.mem 0 1 : Formula 4).conjunction (.ex ((.mem 0 3 : Formula 5).conjunction (rename RankStage.orderedPairFormula ![0,4,1])))

private theorem successorTest_eval {S : V} (trans : IsTransitive S) (y Y r f : Domain E S) :
    successorTest.eval (domainMem S) ![y,Y,r,f] ↔ y.val ∈ Y.val ∧ (⟨f.val,y.val⟩ₖ : V) ∈ r.val := by
  have pair (p : Domain E S) : (rename RankStage.orderedPairFormula (![0,4,1] : Fin 3 → Fin 5)).eval
      (domainMem S) (Fin.cases p ![y,Y,r,f]) ↔ p.val = (⟨f.val,y.val⟩ₖ : V) := by
    have env : Fin.cases p (![y,Y,r,f] : Fin 4 → Domain E S) ∘ (![0,4,1] : Fin 3 → Fin 5) = ![p,f,y] := by
      rw [Matrix.fun_eq_vec_three (Fin.cases p (![y,Y,r,f] : Fin 4 → Domain E S) ∘ (![0,4,1] : Fin 3 → Fin 5))]; rfl
    rw [rename_eval,env]
    exact RankStage.orderedPairFormula_eval trans p f y
  simp only [successorTest,Formula.eval_conjunction,Formula.eval,pair]
  refine and_congr_right fun _ => ⟨fun ⟨p,hp,same⟩ => same ▸ (show p.val ∈ r.val from hp),fun hit => ?_⟩
  exact ⟨⟨_,trans.transitive _ r.property _ hit⟩,hit,rfl⟩

/-- The DC step of the local-collapse argument. The elementary image
may be nontransitive. Short histories on its states belong to the image
and elementarity supplies the next state there. Its ordinal chart gives
a branch at the desired length by least-witness recursion. -/
theorem choice_from_lifted_hull {A : Type} (R : A → A → Prop) {S H : V} (trans : IsTransitive S)
    (j : A → Domain E S) (elementary : ∀ {n : Nat} (φ : Formula n) (v : Fin n → A),
      φ.eval R v ↔ φ.eval (domainMem S) (j ∘ v)) (image : ∀ p : V, p ∈ H ↔ ∃ a, (j a).val = p)
    (κ α : Ordinal V) {e Y r : V} (chart : e ∈ H ^ α.val) (onto : range e = H)
    (hasY : Y ∈ H) (hasR : r ∈ H) (pop : IsNonempty Y)
    (histories : ∀ i ∈ κ.val, ∀ f ∈ (Y ∩ H) ^ i, f ∈ H)
    (total : ∀ i ∈ κ.val, ∀ f ∈ Y ^ i, ∃ y ∈ Y, At E r f y) :
    ∃ s ∈ Y ^ κ.val, ∀ i ∈ κ.val, ∀ y, At E s i y → At E r (s ↾ i) y := by
  obtain ⟨Y',hY⟩ := (image Y).mp hasY
  obtain ⟨r',hr⟩ := (image r).mp hasR
  have populated : IsNonempty (Y ∩ H) := by
    obtain ⟨y,hy⟩ := pop.nonempty
    have start : y ∈ (j Y').val := hY.symm ▸ hy
    let p : Domain E S := ⟨y,trans.transitive _ (j Y').property y start⟩
    have inTarget : (.ex (.mem 0 1) : Formula 1).eval (domainMem S) (j ∘ ![Y']) := ⟨p,start⟩
    obtain ⟨u,found⟩ := (elementary (.ex (.mem 0 1)) ![Y']).mpr inTarget
    have mem : (j u).val ∈ (j Y').val := (elementary (.mem 0 1) ![u,Y']).mp found
    exact ⟨(j u).val,mem_inter_iff.mpr ⟨hY ▸ mem,(image _).mpr ⟨u,rfl⟩⟩⟩
  have included : Y ∩ H ⊆ Y := fun _ h => (mem_inter_iff.mp h).1
  have inner (i : V) (hi : i ∈ κ.val) (f : V) (fn : f ∈ (Y ∩ H) ^ i) :
      ∃ y ∈ Y ∩ H, At E r f y := by
    obtain ⟨f',hf⟩ := (image _).mp (histories i hi f fn)
    obtain ⟨y,hy,edge⟩ := total i hi f (mem_function_of_mem_function_of_subset fn included)
    have inside : y ∈ (j Y').val := hY.symm ▸ hy
    let p : Domain E S := ⟨y,trans.transitive _ (j Y').property y inside⟩
    have hit : (⟨(j f').val,y⟩ₖ : V) ∈ (j r').val := by rw [hf,hr]; exact (at_iff_mem_kpair r f y).mp edge
    have ready := (successorTest_eval trans p (j Y') (j r') (j f')).mpr ⟨inside,hit⟩
    have inTarget : (Formula.ex successorTest).eval (domainMem S) (j ∘ ![Y',r',f']) := by
      refine ⟨p,?_⟩
      have same : Fin.cases p (j ∘ ![Y',r',f']) = ![p,j Y',j r',j f'] := by
        funext i
        have cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
        rcases cases i with rfl | rfl | rfl | rfl <;> rfl
      exact same.symm ▸ ready
    obtain ⟨u,works⟩ := (elementary (Formula.ex successorTest) ![Y',r',f']).mpr inTarget
    have sourceEnv : Fin.cases u (![Y',r',f'] : Fin 3 → A) = ![u,Y',r',f'] := by
      funext i
      have cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
      rcases cases i with rfl | rfl | rfl | rfl <;> rfl
    have right := (elementary successorTest (![u,Y',r',f'] : Fin 4 → A)).mp (sourceEnv ▸ works)
    have trueAt : successorTest.eval (domainMem S) ![j u,j Y',j r',j f'] := by
      simpa only [Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const] using right
    obtain ⟨hy',accepted⟩ := (successorTest_eval trans _ _ _ _).mp trueAt
    rw [hr,hf] at accepted
    exact ⟨(j u).val,mem_inter_iff.mpr ⟨hY ▸ hy',(image _).mpr ⟨u,rfl⟩⟩,(at_iff_mem_kpair _ _ _).mpr accepted⟩
  obtain ⟨q,restricts,rangeEq⟩ := subset_retraction (fun z hz => (mem_inter_iff.mp hz).2 : Y ∩ H ⊆ H) populated
  obtain ⟨s,fn,follows⟩ := history_choice_on_of_enumeration κ α (compose_function chart restricts)
    (compose_onto restricts onto rangeEq) r populated inner
  exact ⟨s,mem_function_of_mem_function_of_subset fn included,follows⟩

end OpenTuring.SetTheory.Forcing
