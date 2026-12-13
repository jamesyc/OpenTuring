module
public import I0_387.Source.NamedBinders
public import I0_387.Source.NamedAtoms

@[expose] public section
namespace I0_387Native.NamedTransport

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.Internal.Tait
open I0_387.Source (put)
open NamedFormula (toSet termLabel relabel)
open OpenTuring.Calculus.SevenHead.Generic

variable {C : CalculusConfig}

local notation "K" => OpenTuring.Calculus.SevenHead.Generic.EqLogic.toLogic (namedLogic C)

private theorem double_negation (a : Nat) : (K).Prov ((K).iff (cneg (cneg a)) a) := by
  apply Logic.Ctx.empty
  refine Logic.Ctx.iffIntro (.dne .head) ?_
  apply Logic.Ctx.deduction
  exact .mp (.hyp (by simp)) .head

private theorem implication_normalization (a b : Nat) :
    (K).Prov ((K).iff ((K).neg ((K).and a ((K).neg b))) ((K).imp a b)) := by
  apply Logic.Ctx.empty
  apply Logic.Ctx.iffIntro
  · apply Logic.Ctx.deduction
    apply Logic.Ctx.byCases b
    · exact .head
    · have both : (K).Ctx [(K).neg b, a, (K).neg ((K).and a ((K).neg b))]
          ((K).and a ((K).neg b)) := .andIntro (.hyp (by simp)) .head
      have excludes : (K).Ctx [(K).neg b, a, (K).neg ((K).and a ((K).neg b))]
          ((K).neg ((K).and a ((K).neg b))) := .hyp (by simp)
      exact (.mp both excludes : (K).Ctx _ (1 : Nat)).explosion b
  · apply Logic.Ctx.deduction
    have both : (K).Ctx [(K).and a ((K).neg b), (K).imp a b] ((K).and a ((K).neg b)) := .head
    exact .mp (.mp both.andLeft (.hyp (by simp))) both.andRight

private theorem compiler_negative {q : Nat} (formed : IsUFormula ℒₛₑₜ q) (env : Nat) :
    (K).Prov ((K).iff (π₂ (tr env q)) (cneg (π₁ (tr env q)))) := by
  rcases tr_pair formed env with same | same
  · rw [same]
    exact (Logic.Ctx.iffRefl _).empty
  · rw [same]
    exact (Logic.Ctx.iffSymm (.thm (double_negation _))).empty

private theorem compiler_implication (a b : SetTheorySemiproposition n) (env : Nat) :
    (K).Prov ((K).iff (π₁ (tr env (⌜a 🡒 b⌝ : Nat)))
      ((K).imp (π₁ (tr env (⌜a⌝ : Nat))) (π₁ (tr env (⌜b⌝ : Nat))))) := by
  have af := (Semiformula.quote_isSemiformula (V := Nat) a).isUFormula
  have bf := (Semiformula.quote_isSemiformula (V := Nat) b).isUFormula
  have quoteNeg : (⌜∼a⌝ : Nat) = Bootstrapping.neg ℒₛₑₜ (⌜a⌝ : Nat) := by simp [Semiformula.quote_def]
  rw [Semiformula.imp_eq, Semiformula.quote_or, quoteNeg, tr_or af.neg bf, negPair, pi₁_pair, (tr_neg af env).2]
  have compared := Logic.Ctx.negCongr (S := (K)) (Γ := [])
    (Logic.Ctx.andCongr (Logic.Ctx.iffRefl (π₁ (tr env (⌜a⌝ : Nat)))) (.thm (compiler_negative bf env)))
  exact (compared.iffTrans (.thm (implication_normalization _ _))).empty

private theorem termLabel_bind {n : Nat} (terms : Nat → SyntacticSemiterm ℒₛₑₜ n)
    (bound offset old name : Nat) :
    termLabel (name ∷ bound) offset ∘ I0_387.Source.SetSyntax.bindTerms terms old =
      put (termLabel bound offset ∘ terms) old name := by
  funext i
  by_cases selected : i = old
  · simp [termLabel, I0_387.Source.SetSyntax.bindTerms, put, selected]
  · simp only [Function.comp_def, termLabel, I0_387.Source.SetSyntax.bindTerms, put, selected, ite_false]
    have quoteShift : (⌜Rew.bShift (terms i)⌝ : Nat) = termBShift ℒₛₑₜ (⌜terms i⌝ : Nat) := by
      simp [Semiterm.quote_def, Semiterm.typed_quote_bShift, Bootstrapping.Semiterm.bShift]
    rw [quoteShift]
    exact vlab_termBShift (⌜terms i⌝ : Bootstrapping.Semiterm Nat ℒₛₑₜ n).isSemiterm.isUTerm name bound offset

theorem read_atom_code {n : Nat} (params : Nat) (r : (ℒₛₑₜ).Rel 2)
    (terms : Fin 2 → SyntacticSemiterm ℒₛₑₜ n) :
    let a := atomL (Encodable.encode r) (vlab (penv params) (poff params) (⌜terms 0⌝ : Nat))
      (vlab (penv params) (poff params) (⌜terms 1⌝ : Nat))
    tr params (⌜(.rel r terms : SetTheorySemiproposition n)⌝ : Nat) = posPair a ∧
      tr params (⌜(.nrel r terms : SetTheorySemiproposition n)⌝ : Nat) = negPair a := by
  let packed : SemitermVec Nat ℒₛₑₜ 2 n := fun i => ⌜terms i⌝
  have domain := codeIn_rel_quote (V := Nat) (L := ℒₛₑₜ) r
  have q0 := SemitermVec.val_nth_eq packed 0
  have q1 := SemitermVec.val_nth_eq packed 1
  have code := quote_rel_def (V := Nat) (L := ℒₛₑₜ) r
  simp only [natCast_nat, Fin.val_zero, Fin.val_one] at q0 q1 code
  constructor
  · rw [Semiformula.quote_rel, tr_rel domain packed.isUTermVec]
    simp only [atom, q0, q1, code]
    rfl
  · rw [Semiformula.quote_nrel, tr_nrel domain packed.isUTermVec]
    simp only [atom, q0, q1, code]
    rfl

private theorem lower_relation {n : Nat} (r : (ℒₛₑₜ).Rel 2)
    (a b : SyntacticSemiterm ℒₛₑₜ n) (bound offset depth family : Nat) :
    π₁ (tr ⟪bound, depth, offset, family⟫ (⌜(.rel r ![a, b] : SetTheorySemiproposition n)⌝ : Nat)) =
      atomL (Encodable.encode r) (termLabel bound offset a) (termLabel bound offset b) := by
  rw [(read_atom_code ⟪bound, depth, offset, family⟫ r ![a, b]).1, posPair, pi₁_pair, penv_mk, poff_mk]
  rfl

/-- The original named formula and Foundation's Tait encoding are
provably equivalent in the exact recoded machine calculus. -/
theorem lowering (p : NamedFormula) {n : Nat} (terms : Nat → SyntacticSemiterm ℒₛₑₜ n)
    (bound offset depth family : Nat)
    (legal : ∀ i, NotRes (termLabel bound offset (terms i))) :
    (K).Prov ((K).iff (π₁ (tr ⟪bound, depth, offset, family⟫ (⌜p.toSet terms⌝ : Nat)))
      (p.relabel (xlab family) depth (termLabel bound offset ∘ terms)).code) := by
  induction p generalizing n terms bound depth with
  | truth =>
    have proof : (K).Prov ((K).iff (cneg (1 : Nat)) 0) :=
      (Logic.Ctx.iffIntro (.thm (namedLogic_truth C)) (.thm ((K).identity 1))).empty
    simpa only [toSet, relabel, NamedFormula.code, Semiformula.quote_verum, tr_verum, posPair, pi₁_pair] using proof
  | falsity =>
    simpa only [toSet, relabel, NamedFormula.code, Semiformula.quote_falsum, tr_falsum, negPair, pi₁_pair] using
      double_negation 1
  | mem a b =>
    rw [toSet, lower_relation]
    rw [show Encodable.encode Language.Set.Rel.mem = 1 from rfl]
    exact mem_atom C _ _ (legal a) (legal b)
  | equal a b =>
    rw [toSet, lower_relation]
    rw [show Encodable.encode Language.Set.Rel.eq = 0 from rfl, atomL, if_pos rfl]
    exact eq_atom C _ _ (legal a).1.symm (legal b).1.symm
  | imp a b ha hb =>
    exact ((Logic.Ctx.thm (compiler_implication (a.toSet terms) (b.toSet terms) ⟪bound, depth, offset, family⟫)).iffTrans
      (Logic.Ctx.impCongr (.thm (ha terms bound depth legal)) (.thm (hb terms bound depth legal)))).empty
  | all a p hp =>
    let fresh := xlab family depth
    let boundTerms := I0_387.Source.SetSyntax.bindTerms terms a
    have formed := (Semiformula.quote_isSemiformula (V := Nat) (p.toSet boundTerms)).isUFormula
    have admissible (i : Nat) : NotRes (termLabel (fresh ∷ bound) offset (boundTerms i)) := by
      change NotRes ((termLabel (fresh ∷ bound) offset ∘ boundTerms) i)
      rw [termLabel_bind]
      by_cases same : i = a
      · simpa [put, same, fresh] using (notRes_xlab family depth)
      · simpa [put, same] using legal i
    have body := hp boundTerms (fresh ∷ bound) (depth + 1) admissible
    rw [termLabel_bind] at body
    rw [toSet, Semiformula.quote_all, tr_all formed, posPair, pi₁_pair, step_mk]
    simpa only [pfam_mk, pdep_mk, relabel, NamedFormula.code, namedLogic_all, fresh, boundTerms] using
      (Logic.Ctx.allCongr fresh (fun _ h => (List.not_mem_nil h).elim) (.thm body)).empty

end I0_387Native.NamedTransport
