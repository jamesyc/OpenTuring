module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.ForcedFormula

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory



open OpenTuring.SetTheory.Forcing OpenTuring.SetTheory.Forcing.RankForcing OpenTuring.SetTheory.Graphs OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.RelativeHierarchy RankGround
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local irreducible] forcedRuleMatrix prefixArgumentDef prefixLedgerDef prefixValuationDef
attribute [local irreducible] unionShape successorShape productShape rankNameLedgerDef exactTableDef

set_option maxHeartbeats 500000 in
private theorem argument (C z lp rp Q o p χ W h : V) : prefixArgumentDef.Evalb ![C,z,lp,rp,Q,o,p,χ,W,h] ↔
      z = (⟨lp,rp⟩ₖ : V) ∧ lp = (⟨Q,o⟩ₖ : V) ∧ rp = (⟨p,χ⟩ₖ : V) ∧ p ∈ Q ∧
      W = ⋃ˢ C ∧ IsOrdinal h ∧ h ⊆ W ∧ (∀ x ∈ W, IsOrdinal x → x ∈ h) ∧ Q ⊆ W := by
  have union : unionShape.Eval (W :> fun _ : Fin 1 => C) Empty.elim ↔ W = ⋃ˢ C := by
    have env : (W :> fun _ : Fin 1 => C) = ![W,C] := by funext i; fin_cases i <;> rfl
    rw [env]
    simpa only [Semiformula.Evalb.eq_1] using unionShape_eval W C
  simp [prefixArgumentDef,pair_defines.iff,union,IsOrdinal.defined.iff,subset_def,Matrix.comp_vecCons',
      Function.comp_def,Matrix.vec_single_eq_const,Semiformula.Evalb.eq_1]

set_option maxHeartbeats 500000 in
private theorem construction (W C Q h l f B wn names cn : V) : prefixLedgerDef.Evalb ![W,C,Q,h,l,f,B,wn,names,cn] ↔
      l = SetTheory.succ h ∧ RankNameLedger W C Q h l f ∧ (⟨h,B⟩ₖ : V) ∈ f ∧
      wn = B ×ˢ Q ∧ (∀ x ∈ names, x ∈ C ∧ x ⊆ wn) ∧
      (∀ x ∈ C, x ⊆ wn → x ∈ names) ∧ cn = names ×ˢ Q := by
  have succ : successorShape.Eval (l :> fun _ : Fin 1 => h) Empty.elim ↔ l = SetTheory.succ h := by
    have env : (l :> fun _ : Fin 1 => h) = ![l,h] := by funext i; fin_cases i <;> rfl
    rw [env]
    simpa only [Semiformula.Evalb.eq_1] using successorShape_eval l h
  have productRead (P X Y : V) :
      productShape.Eval (P :> X :> fun _ : Fin 1 => Y) Empty.elim ↔ P = X ×ˢ Y := by
    have env : (P :> X :> fun _ : Fin 1 => Y) = ![P,X,Y] := by funext i; fin_cases i <;> rfl
    rw [env]
    simpa only [Semiformula.Evalb.eq_1] using productShape_eval P X Y
  have prod₀ := productRead wn B Q
  have prod₁ := productRead cn names Q
  have ledger : rankNameLedgerDef.Eval (W :> C :> Q :> h :> l :> fun _ : Fin 1 => f) Empty.elim ↔ RankNameLedger W C Q h l f := by
    have env : (W :> C :> Q :> h :> l :> fun _ : Fin 1 => f) = ![W,C,Q,h,l,f] := by
      funext i; fin_cases i <;> rfl
    rw [env]
    simpa only [Semiformula.Evalb.eq_1] using rankNameLedger_eval W C Q h l f

  simp [prefixLedgerDef,edge_defines.iff,succ,ledger,prod₀,prod₁,subset_def,Matrix.comp_vecCons',
      Function.comp_def,Matrix.vec_single_eq_const,Semiformula.Evalb.eq_1]

set_option maxHeartbeats 500000 in
omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem valuation (S R cert Q o p wn cn χ bad : V) : prefixValuationDef.Evalb ![S,R,cert,Q,o,p,wn,cn,χ,bad] ↔
      IsTransitive S ∧ wn ∈ S ∧ cn ∈ S ∧ χ ∈ S ∧ bad ∈ S ∧
      exactTableDef.Evalb ![S,Q,o,R] ∧ R ∈ cert ∧ (∀ a ∈ cert, a = R) ∧
      (translate badTableFormula).Evalb ![S,cert,Q,o,p,wn,cn,χ,bad] := by
  simp [prefixValuationDef,IsTransitive.defined.iff,Matrix.comp_vecCons',Function.comp_def,
      Matrix.vec_single_eq_const,Semiformula.Evalb.eq_1]

set_option maxHeartbeats 500000 in
omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem joined (C z lp rp Q o p χ W h l f B wn names cn S R cert bad : V) : forcedRuleMatrix.Evalb ![C,z,lp,rp,Q,o,p,χ,W,h,l,f,B,wn,names,cn,S,R,cert,bad] ↔
      prefixArgumentDef.Evalb ![C,z,lp,rp,Q,o,p,χ,W,h] ∧ prefixLedgerDef.Evalb ![W,C,Q,h,l,f,B,wn,names,cn] ∧
      prefixValuationDef.Evalb ![S,R,cert,Q,o,p,wn,cn,χ,bad] := by
  simp [forcedRuleMatrix,Semiformula.Evalb.eq_1,Semiformula.eval_substs,
      Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

set_option maxHeartbeats 850000 in
theorem forcedRuleMatrix_eval
    (C z lp rp Q o p χ W h l f B wn names cn S R cert bad : V) :
    forcedRuleMatrix.Evalb ![C,z,lp,rp,Q,o,p,χ,W,h,l,f,B,wn,names,cn,S,R,cert,bad] ↔
      z = (⟨lp,rp⟩ₖ : V) ∧ lp = (⟨Q,o⟩ₖ : V) ∧ rp = (⟨p,χ⟩ₖ : V) ∧ p ∈ Q ∧
      W = ⋃ˢ C ∧ IsOrdinal h ∧ h ⊆ W ∧ (∀ x ∈ W, IsOrdinal x → x ∈ h) ∧
      Q ⊆ W ∧ l = SetTheory.succ h ∧ RankNameLedger W C Q h l f ∧ (⟨h,B⟩ₖ : V) ∈ f ∧
      wn = B ×ˢ Q ∧ (∀ x ∈ names, x ∈ C ∧ x ⊆ wn) ∧
      (∀ x ∈ C, x ⊆ wn → x ∈ names) ∧ cn = names ×ˢ Q ∧
      IsTransitive S ∧ wn ∈ S ∧ cn ∈ S ∧ χ ∈ S ∧ bad ∈ S ∧
      exactTableDef.Evalb ![S,Q,o,R] ∧ R ∈ cert ∧ (∀ a ∈ cert, a = R) ∧
      (translate badTableFormula).Evalb ![S,cert,Q,o,p,wn,cn,χ,bad] := by
  rw [joined,argument,construction,valuation]
  simp only [and_assoc]

end OpenTuring.Theory.I0.Iteration.InverseReflection
