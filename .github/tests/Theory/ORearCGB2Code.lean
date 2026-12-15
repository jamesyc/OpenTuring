module
import OpenTuring.ClassicalProof.Arithmetic.Internal.FormulaInduction
import OpenTuring.Theory.ZF.ORear.Internal.DecodeCGB2

/-! The three CGB2 consumers share arithmetic, not base cases or lookup state. -/

set_option warningAsError true

open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM OpenTuring.Theory.ZF.ORear.Internal

variable {M : Type} [PAStructure M] [PAModel M]

example :
    cgbDecA (0 : PAM M) = fImpA (fBotA M) (fBotA M) ∧ cgbDecA (1 : PAM M) = fBotA M ∧
    cgbDecA (2 : PAM M) = fBotA M ∧ cgbDecA (3 : PAM M) = fImpA (fBotA M) (fBotA M) := by
  refine ⟨cgbDecA_zero, cgbDecA_one, ?_, ?_⟩
  · rw [← cFA_pam_eq, cgbDecA_cF]
  · rw [cgbDecA_lt4 (by simpa using CGB2Code.lt4 (M := M) 3 (by decide)),
      ite_eq_right (Ne.symm pne13), ite_eq_right (Ne.symm pne23)]

example (v c : PAM M) (hc : c < 4) :
    (cPureMemA c = 1 ↔ c = 0 ∨ c = 2) ∧ cUsesVarA v c = 0 := by
  refine ⟨⟨cPureMemA_lt4 hc, ?_⟩, cUsesVarA_lt4 v hc⟩
  rintro (rfl | rfl)
  · exact cPureMemA_zero
  · rw [← cFA_pam_eqR, cPureMemA_cFA]

example (x a : PAM M) :
    cgbDecA (cIA (PAM M) x a) = fImpA (cgbDecA x) (cgbDecA a) ∧
    cgbDecA (cQA (PAM M) x a) = fAllA x (cgbDecA a) ∧
    cgbDecA (cMA (PAM M) x a) = fNegA (fMemA a x) ∧
    cgbDecA (cEA (PAM M) x a) = fNegA (fEqA x a) :=
  ⟨cgbDecA_cI (cIA_ne_zero x a), cgbDecA_cQ x a, cgbDecA_cM x a, cgbDecA_cE x a⟩

example (v a b : PAM M) :
    (cPureMemA (cIA (PAM M) a b) = 1 ↔ cPureMemA a = 1 ∧ cPureMemA b = 1) ∧
    cPureMemA (cQA (PAM M) a b) = cPureMemA b ∧
    cPureMemA (cMA (PAM M) a b) = 1 ∧ cPureMemA (cEA (PAM M) a b) = 0 ∧
    (cUsesVarA v (cIA (PAM M) a b) = 0 ↔ cUsesVarA v a = 0 ∧ cUsesVarA v b = 0) ∧
    (cUsesVarA v (cQA (PAM M) a b) = 0 ↔ v ≠ a ∧ cUsesVarA v b = 0) ∧
    (cUsesVarA v (cMA (PAM M) a b) = 0 ↔ v ≠ a ∧ v ≠ b) ∧
    (cUsesVarA v (cEA (PAM M) a b) = 0 ↔ v ≠ a ∧ v ≠ b) :=
  ⟨cPureMemA_cIA a b, cPureMemA_cQA a b, cPureMemA_cMA a b, cPureMemA_cEA a b,
    cUsesVarA_cIA v a b, cUsesVarA_cQA v a b, cUsesVarA_cMA v a b, cUsesVarA_cEA v a b⟩

-- The decoder has no external lookup argument. In the remaining raw steps,
-- a lookup that inspects its argument distinguishes resetting from forwarding.
example (v a b : PAM M) :
    let L := fun _ arg res : PAM M ↦ res = arg
    let c := cIA (PAM M) a b
    cPureMemStep L c v 0 ∧
      cUsesVarStep L c v (if v = 0 then v else 1) := by
  intro L c
  obtain ⟨hc, _, ht⟩ := CGB2Code.decode_cI a b
  exact ⟨.inr (.inl ⟨hc, ht, 0, 0, rfl, rfl, by simp⟩),
    .inr (.inl ⟨hc, ht, v, v, rfl, rfl, rfl⟩)⟩

example (v a b : PAM M) :
    cgbDecA (cQA (PAM M) v (cMA (PAM M) a b)) = fAllA v (fNegA (fMemA b a)) := by
  rw [cgbDecA_cQ, cgbDecA_cM]

example {k : Nat} {code : (Fin k → PAM M) → PAM M} (h : PAFunN k code) :
    PAFunN k (fun xs ↦ cgbDecA (code xs)) := paFun_cgbDecA h
