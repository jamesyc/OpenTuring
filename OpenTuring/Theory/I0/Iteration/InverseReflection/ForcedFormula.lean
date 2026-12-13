module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Choice
public import OpenTuring.Theory.I0.Iteration.InverseReflection.FormulaHull
public import OpenTuring.SetTheory.Forcing.CheckEmbedding
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankBadTable

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)

open OpenTuring.SetTheory.Forcing OpenTuring.SetTheory.Forcing.RankForcing OpenTuring.SetTheory.Graphs OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.RelativeHierarchy RankGround
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def productShape : SetTheorySemisentence 3 :=
  “P X Y. (∀ a ∈ P, ∃ x ∈ X, ∃ y ∈ Y, !pairDef a x y) ∧
    ∀ x ∈ X, ∀ y ∈ Y, ∃ a ∈ P, !pairDef a x y”

theorem productShape_eval (P X Y : V) :
    productShape.Evalb ![P,X,Y] ↔ P = X ×ˢ Y := by
  simp [productShape,pair_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  constructor
  · rintro ⟨l,r⟩
    exact SetTheory.subset_antisymm (fun a ha => mem_prod_iff.mpr (l a ha))
      (fun a ha => by obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp ha; exact r x hx y hy)
  · rintro rfl
    exact ⟨fun a ha => mem_prod_iff.mp ha,fun x hx y hy => mem_prod_iff.mpr ⟨x,hx,y,hy,rfl⟩⟩

@[expose] def unionShape : SetTheorySemisentence 2 :=
  “W C. (∀ z ∈ W, ∃ a ∈ C, z ∈ a) ∧ ∀ a ∈ C, ∀ z ∈ a, z ∈ W”

theorem unionShape_eval (W C : V) : unionShape.Evalb ![W,C] ↔ W = ⋃ˢ C := by
  simp [unionShape,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  constructor
  · rintro ⟨l,r⟩
    apply mem_ext_iff.mpr
    exact fun z => ⟨fun hz => mem_sUnion_iff.mpr (l z hz),fun hz => by
      obtain ⟨a,ha,za⟩ := mem_sUnion_iff.mp hz
      exact r a ha z za⟩
  · rintro rfl
    exact ⟨fun _ h => mem_sUnion_iff.mp h,fun a ha z za => mem_sUnion_iff.mpr ⟨a,ha,za⟩⟩

@[expose] def successorShape : SetTheorySemisentence 2 :=
  “l h. h ∈ l ∧ (∀ a ∈ h, a ∈ l) ∧ ∀ a ∈ l, a = h ∨ a ∈ h”

theorem successorShape_eval (l h : V) : successorShape.Evalb ![l,h] ↔ l = SetTheory.succ h := by
  simp [successorShape,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  constructor
  · rintro ⟨first,lower,upper⟩
    exact mem_ext_iff.mpr fun x => ⟨fun hx => mem_succ_iff.mpr (upper x hx),
      fun hx => (mem_succ_iff.mp hx).elim (fun e => e.symm ▸ first) (lower x)⟩
  · rintro rfl
    exact ⟨mem_succ_self h,fun _ hx => mem_succ_iff.mpr (.inr hx),fun _ hx => mem_succ_iff.mp hx⟩

@[expose] noncomputable def packedPrefix (Q o p χ : V) := (⟨⟨Q,o⟩ₖ,⟨p,χ⟩ₖ⟩ₖ : V)

@[expose] def prefixArgumentDef : SetTheorySemisentence 10 :=
  “C z lpart rpart Q o p chi W h.
     !pairDef z lpart rpart ∧ !pairDef lpart Q o ∧ !pairDef rpart p chi ∧ p ∈ Q ∧
     !unionShape W C ∧ !IsOrdinal.dfn h ∧ (∀ x ∈ h, x ∈ W) ∧ (∀ x ∈ W, !IsOrdinal.dfn x → x ∈ h) ∧
     (∀ q ∈ Q, q ∈ W)”

@[expose] def prefixLedgerDef : SetTheorySemisentence 10 :=
  “W C Q h l f B wn names cn. !successorShape l h ∧ !rankNameLedgerDef W C Q h l f ∧ !edgeDef f h B ∧
     !productShape wn B Q ∧ (∀ x ∈ names, x ∈ C ∧ ∀ t ∈ x, t ∈ wn) ∧
     (∀ x ∈ C, (∀ t ∈ x, t ∈ wn) → x ∈ names) ∧ !productShape cn names Q”

@[expose] def prefixValuationDef : SetTheorySemisentence 10 :=
  let test := translate badTableFormula
  “S R cert Q o p wn cn chi bad.
     !IsTransitive.dfn S ∧ wn ∈ S ∧ cn ∈ S ∧ chi ∈ S ∧ bad ∈ S ∧
     !exactTableDef S Q o R ∧ R ∈ cert ∧ (∀ a ∈ cert, a = R) ∧
     !test S cert Q o p wn cn chi bad”

/-- The witnesses are read by three bounded parts: the fixed parameters,
the rank-name ledger, and the forcing test. -/
@[expose] def forcedRuleMatrix : SetTheorySemisentence 20 :=
  “C z lpart rpart Q o p chi W h l f B wn names cn S R cert bad.
    !prefixArgumentDef C z lpart rpart Q o p chi W h ∧
    !prefixLedgerDef W C Q h l f B wn names cn ∧
    !prefixValuationDef S R cert Q o p wn cn chi bad”

def forcedRuleDef : SetTheorySemisentence 2 :=
  “C z. ∃ lpart rpart Q o p chi W h l f B wn names cn S R cert bad,
    !forcedRuleMatrix C z lpart rpart Q o p chi W h l f B wn names cn S R cert bad”

theorem forcedRuleMatrix_bounded : ℬ[∈, ℒₛₑₜ].Closure forcedRuleMatrix := by
  have pair := pair_bounded
  have edge := edge_bounded
  have f := rankNameLedger_bounded
  have eq := exactTable_bounded
  have test := translate_bounded badTableFormula
  have prod : ℬ[∈, ℒₛₑₜ].Closure productShape := by
    unfold productShape
    repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
      apply imp_bound | apply Bounding.Closure.and
  have union : ℬ[∈, ℒₛₑₜ].Closure unionShape := by
    unfold unionShape
    repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
      apply imp_bound | apply Bounding.Closure.and | apply Bounding.Closure.or | apply Bounding.Closure.rew |
      exact Bounding.Closure.rel _ _
  have next : ℬ[∈, ℒₛₑₜ].Closure successorShape := by
    unfold successorShape
    repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
      apply imp_bound | apply Bounding.Closure.and | apply Bounding.Closure.or | apply Bounding.Closure.rew |
      exact Bounding.Closure.rel _ _
  have tr : ℬ[∈, ℒₛₑₜ].Closure IsTransitive.dfn := by
    unfold IsTransitive.dfn isSubsetOf
    repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
      apply imp_bound | apply Bounding.Closure.and | apply Bounding.Closure.or | apply Bounding.Closure.rew |
      exact Bounding.Closure.rel _ _
  have ordinal : ℬ[∈, ℒₛₑₜ].Closure IsOrdinal.dfn := by
    unfold IsOrdinal.dfn
    repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
      apply imp_bound | apply Bounding.Closure.and | apply Bounding.Closure.or | apply Bounding.Closure.rew |
      exact Bounding.Closure.rel _ _
  have arg : ℬ[∈, ℒₛₑₜ].Closure prefixArgumentDef := by
    unfold prefixArgumentDef
    repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
      apply imp_bound | apply Bounding.Closure.and | apply Bounding.Closure.or | apply Bounding.Closure.rew |
      exact Bounding.Closure.rel _ _
  have ledger : ℬ[∈, ℒₛₑₜ].Closure prefixLedgerDef := by
    unfold prefixLedgerDef
    repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
      apply imp_bound | apply Bounding.Closure.and | apply Bounding.Closure.or | apply Bounding.Closure.rew |
      exact Bounding.Closure.rel _ _
  have val : ℬ[∈, ℒₛₑₜ].Closure prefixValuationDef := by
    unfold prefixValuationDef
    repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
      apply imp_bound | apply Bounding.Closure.and | apply Bounding.Closure.or | apply Bounding.Closure.rew |
      exact Bounding.Closure.rel _ _
  unfold forcedRuleMatrix
  repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
    apply imp_bound | apply Bounding.Closure.and


attribute [local irreducible] forcedRuleMatrix prefixArgumentDef prefixLedgerDef prefixValuationDef
attribute [local irreducible] unionShape successorShape productShape rankNameLedgerDef exactTableDef

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty V] in
theorem forcedRule_witness (C x : V) :
    forcedRuleDef.Evalb ![C,x] ↔ ∃ v : Fin 18 → V, forcedRuleMatrix.Evalb (C :> x :> v) := by
  have view : forcedRuleDef.Evalb ![C,x] ↔
      ∃ lpart rpart Q o p χ W h l f B wn names cn S R cert bad : V,
        forcedRuleMatrix.Evalb ![C,x,lpart,rpart,Q,o,p,χ,W,h,l,f,B,wn,names,cn,S,R,cert,bad] := by
    simp [forcedRuleDef,Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  refine view.trans ⟨?_,?_⟩
  · rintro ⟨lpart,rpart,Q,o,p,χ,W,h,l,f,B,wn,names,cn,S,R,cert,bad,yes⟩
    exact ⟨![lpart,rpart,Q,o,p,χ,W,h,l,f,B,wn,names,cn,S,R,cert,bad],yes⟩
  · rintro ⟨v,yes⟩
    refine ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,?_⟩
    have names : ![v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17] = v := by
      funext i; fin_cases i <;> rfl
    rw [← names] at yes
    exact yes

omit [Nonempty V] in
theorem forcedRule_out_of_stage {D : V} (tr : IsTransitive D)
    (c a : Domain (fun x y : V => x ∈ y) D) (yes : forcedRuleDef.Evalb ![c,a]) :
    forcedRuleDef.Evalb ![c.val,a.val] := by
  obtain ⟨v,h⟩ := (forcedRule_witness c a).mp yes
  apply (forcedRule_witness c.val a.val).mpr
  refine ⟨Subtype.val ∘ v,?_⟩
  have matrix := (bounded_set_absolute tr forcedRuleMatrix_bounded (c :> a :> v)).mp h
  simpa only [Matrix.comp_vecCons''] using matrix

omit [Nonempty V] in
theorem forcedRule_upward {D T : V} (trD : IsTransitive D) (trT : IsTransitive T) (sub : D ⊆ T)
    (c a : Domain (fun x y : V => x ∈ y) D) (yes : forcedRuleDef.Evalb ![c,a]) :
    forcedRuleDef.Evalb
      (![⟨c.val,sub _ c.property⟩,⟨a.val,sub _ a.property⟩] : Fin 2 → Domain (fun x y : V => x ∈ y) T) := by
  let inc (u : Domain (fun x y : V => x ∈ y) D) : Domain (fun x y : V => x ∈ y) T := ⟨u.val,sub _ u.property⟩
  obtain ⟨v,h⟩ := (forcedRule_witness c a).mp yes
  apply (forcedRule_witness (inc c) (inc a)).mpr
  refine ⟨inc ∘ v,?_⟩
  have first := bounded_set_absolute trD forcedRuleMatrix_bounded (c :> a :> v)
  have second := bounded_set_absolute trT forcedRuleMatrix_bounded (inc c :> inc a :> inc ∘ v)
  have env : Subtype.val ∘ (inc c :> inc a :> inc ∘ v) = Subtype.val ∘ (c :> a :> v) := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => rfl) j) i
  exact second.mpr (env.symm ▸ first.mp h)

end OpenTuring.Theory.I0.Iteration.InverseReflection
