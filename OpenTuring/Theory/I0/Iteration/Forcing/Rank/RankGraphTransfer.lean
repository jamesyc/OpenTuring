module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankLift

@[expose] public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval)
open InverseReflection (pairDef edgeDef pair_bounded edge_bounded pair_defines edge_defines ball_bound bex_bound imp_bound bounded_set_absolute)
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure

def functionDef : SetTheorySemisentence 3 :=
  “g D Y. (∀ p ∈ g, ∃ x ∈ D, ∃ y ∈ Y, !pairDef p x y) ∧
    ∀ x ∈ D, ∃ y ∈ Y, !edgeDef g x y ∧ ∀ z ∈ Y, !edgeDef g x z → z = y”

theorem function_bounded : ℬ[∈, ℒₛₑₜ].Closure functionDef := by
  have pair := pair_bounded
  have edge := edge_bounded
  unfold functionDef
  repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
    apply imp_bound | apply Bounding.Closure.and | exact Bounding.Closure.rel _ _

variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
theorem function_defines : Defined (fun v : Fin 3 → V => v 0 ∈ v 2 ^ v 1) functionDef := by
  refine .mk fun v => ?_
  have law : functionDef.Evalb v ↔ (∀ p ∈ v 0, ∃ x ∈ v 1, ∃ y ∈ v 2, p = (⟨x,y⟩ₖ : V)) ∧
      ∀ x ∈ v 1, ∃ y ∈ v 2, (⟨x,y⟩ₖ : V) ∈ v 0 ∧ ∀ z ∈ v 2, (⟨x,z⟩ₖ : V) ∈ v 0 → z = y := by
    simp [functionDef,pair_defines.iff,edge_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  rw [law]
  constructor
  · rintro ⟨entries,total⟩
    apply mem_function.intro fun p hp => mem_prod_iff.mpr (entries p hp)
    intro x hx
    obtain ⟨y,hy,hit,only⟩ := total x hx
    exact ⟨y,hit,fun z h => only z (kpair_mem_iff.mp (mem_prod_iff.mpr (entries _ h))).2 h⟩
  · intro fn
    refine ⟨fun p hp => mem_prod_iff.mp (subset_prod_of_mem_function fn p hp),fun x hx => ?_⟩
    obtain ⟨y,hit,unique⟩ := exists_unique_of_mem_function fn x hx
    exact ⟨y,(mem_of_mem_functions fn hit).2,hit,fun z _ h => unique z h⟩

variable {S : V} {T : W}
local notation "PtV" => Domain (fun x y : V => x ∈ y) S
local notation "PtW" => Domain (fun x y : W => x ∈ y) T
omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem elementarity_bounded (sTrans : IsTransitive S) (tTrans : IsTransitive T) (L : PtV → PtW)
    (elementary : ∀ {n : Nat} (φ : Formula n) (v : Fin n → PtV), φ.eval (domainMem S) v ↔ φ.eval (domainMem T) (L ∘ v)) {n : Nat} (φ : SetTheorySemisentence n) (bd : ℬ[∈, ℒₛₑₜ].Closure φ) (v : Fin n → PtV) :
    φ.Evalb (Subtype.val ∘ v) ↔ φ.Evalb (Subtype.val ∘ L ∘ v) := by
  have source := bounded_set_absolute sTrans bd v
  have target := bounded_set_absolute tTrans bd (L ∘ v)
  have middle := elementary (lower φ id Empty.elim) v
  have left := lower_eval φ id Empty.elim v
  have right := lower_eval φ id Empty.elim (L ∘ v)
  have l : (lower φ id Empty.elim).eval (domainMem S) v ↔ φ.Evalb v := by
    simpa only [Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1,OpenTuring.Theory.I0.Iteration.stage_mem] using left
  have r : (lower φ id Empty.elim).eval (domainMem T) (L ∘ v) ↔ φ.Evalb (L ∘ v) := by
    simpa only [Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1,OpenTuring.Theory.I0.Iteration.stage_mem] using right
  exact source.symm.trans (l.symm.trans (middle.trans (r.trans target)))

theorem elementarity_functions (sTrans : IsTransitive S) (tTrans : IsTransitive T) (L : PtV → PtW)
    (elementary : ∀ {n : Nat} (φ : Formula n) (v : Fin n → PtV), φ.eval (domainMem S) v ↔ φ.eval (domainMem T) (L ∘ v)) (g D Y : PtV) (fn : g.val ∈ Y.val ^ D.val) :
    (L g).val ∈ (L Y).val ^ (L D).val := by
  have transfer := elementarity_bounded sTrans tTrans L elementary functionDef function_bounded ![g,D,Y]
  simpa using (function_defines.iff _).mp (transfer.mp ((function_defines.iff _).mpr fn))

theorem elementarity_edge (sTrans : IsTransitive S) (tTrans : IsTransitive T) (L : PtV → PtW)
    (elementary : ∀ {n : Nat} (φ : Formula n) (v : Fin n → PtV), φ.eval (domainMem S) v ↔ φ.eval (domainMem T) (L ∘ v)) (g x y : PtV) (hit : (⟨x.val,y.val⟩ₖ : V) ∈ g.val) :
    (⟨(L x).val,(L y).val⟩ₖ : W) ∈ (L g).val := by
  have transfer := elementarity_bounded sTrans tTrans L elementary edgeDef edge_bounded ![g,x,y]
  simpa using (edge_defines.iff _).mp (transfer.mp ((edge_defines.iff _).mpr hit))

end OpenTuring.SetTheory.Forcing.RankForcing
