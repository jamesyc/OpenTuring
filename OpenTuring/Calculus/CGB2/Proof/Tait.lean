module
public import OpenTuring.Calculus.CGB2.Proof.Logic
public import OpenTuring.Calculus.CGB2.Certificates.RawArithmetic
public import OpenTuring.Calculus.SevenHead.Internal.CGB2Recode
public import OpenTuring.Calculus.SevenHead.Internal.Tait.Derivation
public import OpenTuring.Arithmetic.NativePA.Definability
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Proof.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.Internal.Tait
open OpenTuring.Calculus.SevenHead.Generic OpenTuring.Calculus.SevenHead.Generic.Logic
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.CGB2.Proof.Logic
open OpenTuring.Calculus.CGB2.Certificates.Formula (raw_cIA raw_cQA raw_cMA raw_cEA raw_ofNatA cantor_modelCantor)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := OpenTuring.Arithmetic.NativePA.arithmeticStructure V
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

abbrev label (x : V) : PAM V := ⟨x⟩
noncomputable def encode (p : V) : PAM V := ⟨CGB2Recode.recode p⟩

@[simp] theorem encode_zero : encode (0 : V) = 0 := PAM.ext CGB2Recode.recode_zero
@[simp] theorem raw_falsum : (cFA (PAM V)).raw = (2 : V) := raw_ofNatA 2

@[simp] theorem encode_one : encode (1 : V) = cFA (PAM V) := by
  apply PAM.ext
  simp only [encode,CGB2Recode.recode_one,raw_falsum]

theorem encode_imp {a b : V} (nonzero : a ≠ 0 ∨ b ≠ 0) :
    encode (imp a b) = cIA (PAM V) (encode a) (encode b) := by
  apply PAM.ext
  simp [encode,CGB2Recode.recode_imp nonzero,raw_cIA,CGB2Recode.node,
    OpenTuring.Calculus.CGB2.Certificates.Formula.node,cantor_modelCantor]

@[simp] theorem encode_all (x a : V) :
    encode (all x a) = cQA (PAM V) (label x) (encode a) := by
  apply PAM.ext
  simp [encode,raw_cQA,CGB2Recode.node,OpenTuring.Calculus.CGB2.Certificates.Formula.node,cantor_modelCantor]

theorem encode_mem {a b : V} (nonzero : a ≠ 0 ∨ b ≠ 0) :
    encode (mem a b) = cMtA (label a) (label b) := by
  apply PAM.ext
  simp [encode,CGB2Recode.recode_mem nonzero,cMtA,raw_falsum,raw_cIA,raw_cMA,
    CGB2Recode.node,OpenTuring.Calculus.CGB2.Certificates.Formula.node,cantor_modelCantor,label]

/-- The sole non-homomorphic source implication, `0 → 0 = 0`, maps to
provably equivalent native theorems. All other constructors commute exactly. -/
noncomputable def codeMap (P : Extension V) : CodeMap (codes : Codes V) (logic P) where
  formula := encode
  label := label
  imp a b := by
    by_cases nonzero : a ≠ 0 ∨ b ≠ 0
    · exact (Ctx.iffOfEq (encode_imp nonzero)).empty
    · push Not at nonzero
      obtain ⟨rfl,rfl⟩ := nonzero
      have zero := (CGB2Recode.imp_zero_iff (0 : V) 0).mpr ⟨rfl,rfl⟩
      change (logic P).Prov ((logic P).iff (encode (imp 0 0))
        ((logic P).imp (encode 0) (encode 0)))
      rw [zero,encode_zero]
      exact (Ctx.iffIntro (.thm ((logic P).identity 0)) (.thm (P.base cProof_zero))).empty
  all x a := (Ctx.iffOfEq (encode_all x a)).empty
  bot := (Ctx.iffOfEq encode_one).empty

theorem mapped_and (P : Extension V) (a b : V) :
    (logic P).Prov ((logic P).iff (encode (cand a b))
      ((logic P).and (encode a) (encode b))) :=
  (codeMap P).and a b

theorem mapped_iff (P : Extension V) (a b : V) :
    (logic P).Prov ((logic P).iff (encode (ciff a b))
      ((logic P).iff (encode a) (encode b))) :=
  (codeMap P).iff a b

/-- The two equivalent presentations of extensional equality agree after
recoding: a conjunction of universal formulas and a universal conjunction. -/
theorem encode_equality (P : Extension V) (a b : V) :
    (logic P).Prov ((logic P).iff (encode (ceqv a b))
      (cEqMuA (label (rlab 0)) (label a) (label b))) := by
  let u : V := rlab 0
  have nz : u ≠ 0 := by simp [u,rlab]
  have left : (logic P).Prov ((logic P).iff
      (encode (ciff (mem u a) (mem u b)))
      ((logic P).iff (cMtA (label u) (label a)) (cMtA (label u) (label b)))) := by
    simpa only [encode_mem (Or.inl nz)] using mapped_iff P (mem u a) (mem u b)
  have right : (logic P).Prov ((logic P).iff
      (encode (ciff (mem a u) (mem b u)))
      ((logic P).iff (cMtA (label a) (label u)) (cMtA (label b) (label u)))) := by
    simpa only [encode_mem (Or.inr nz)] using mapped_iff P (mem a u) (mem b u)
  have split := mapped_and P (all u (ciff (mem u a) (mem u b)))
    (all u (ciff (mem a u) (mem b u)))
  have renamed := Ctx.andCongr (Γ := []) (.thm ((logic P).allIff (label u) left))
    (.thm ((logic P).allIff (label u) right))
  have joined := (logic P).allAnd (label u)
    ((logic P).iff (cMtA (label u) (label a)) (cMtA (label u) (label b)))
    ((logic P).iff (cMtA (label a) (label u)) (cMtA (label b) (label u)))
  apply Ctx.empty
  exact Ctx.iffTrans
    (Ctx.iffTrans (.thm (by simpa only [encode_all, ceqv, u, logic, CommutingLogic.toLogic] using split))
      renamed)
    (Ctx.thm joined).iffSymm


omit [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem label_ne {a b : V} (h : a ≠ b) : label a ≠ label b :=
  fun equal => h (congrArg PAM.raw equal)

theorem mapped_imp (P : Extension V) (a b : V)
    (proof : (logic P).Prov ((logic P).imp (encode a) (encode b))) :
    P.Prov (encode (imp a b)) :=
  ((Ctx.thm ((codeMap P).imp a b)).iffMpr (.thm proof)).empty

theorem equality_symm (P : Extension V) (a b : V) :
    P.Prov (encode (imp (ceqv a b) (ceqv b a))) := by
  apply mapped_imp
  exact ((Ctx.impCongr (.thm (encode_equality P a b))
    (.thm (encode_equality P b a))).iffMpr
      (.thm (P.base (tA_eqm_symm (label (rlab 0)) (label a) (label b))))).empty

theorem equality_trans (P : Extension V) (a b d : V) :
    P.Prov (encode (imp (ceqv a b) (imp (ceqv b d) (ceqv a d)))) := by
  apply mapped_imp
  have inner := Ctx.iffTrans (Γ := []) (.thm ((codeMap P).imp (ceqv b d) (ceqv a d)))
    (Ctx.impCongr (.thm (encode_equality P b d)) (.thm (encode_equality P a d)))
  exact ((Ctx.impCongr (.thm (encode_equality P a b)) inner).iffMpr
    (.thm (P.base (tA_eqm_trans (label (rlab 0)) (label a) (label b) (label d))))).empty

theorem equality_vacuous (P : Extension V) (a b c : V)
    (hca : c ≠ a) (hcb : c ≠ b) (hc : c ≠ rlab 0) :
    P.Prov (encode (imp (ceqv a b) (all c (ceqv a b)))) := by
  apply mapped_imp
  rw [encode_all]
  exact ((Ctx.impCongr (.thm (encode_equality P a b))
    (.thm ((logic P).allIff (label c) (encode_equality P a b)))).iffMpr
      (.thm (P.base (cProof_cVacQuant (label c) _ (cPureMemA_cEqMuA _ _ _)
        (cUsesVarA_cEqMuA_false (label_ne hc) (label_ne hca) (label_ne hcb)))))).empty

theorem membership_vacuous (P : Extension V) (a b c : V)
    (hca : c ≠ a) (hcb : c ≠ b) :
    P.Prov (encode (imp (mem a b) (all c (mem a b)))) := by
  apply mapped_imp
  rw [encode_all]
  by_cases nonzero : a ≠ 0 ∨ b ≠ 0
  · rw [encode_mem nonzero]
    exact P.base (cProof_cVacQuant (label c) _ (cPureMemA_cMtA _ _)
      (cUsesVarA_cMtA_false (label_ne hca) (label_ne hcb)))
  · push Not at nonzero
    obtain ⟨rfl,rfl⟩ := nonzero
    rw [show mem (0 : V) 0 = 1 by simp only [mem, (CGB2Recode.cantor_zero_iff (0 : V) 0).mpr ⟨rfl,rfl⟩, mul_zero,zero_add],encode_one]
    exact (logic P).botVacuity (label c)

theorem equality_witness (P : Extension V) (x y : V)
    (hxy : x ≠ y) (hx : x ≠ rlab 0) (hy : y ≠ rlab 0) :
    P.Prov (encode (cex x (ceqv y x))) := by
  let u : V := rlab 0
  let w : V := max (max x y) u + 1
  have fresh (a : V) (bound : a ≤ max (max x y) u) : label w ≠ label a :=
    label_ne (ne_of_gt (lt_of_le_of_lt bound (lt_add_one _)))
  have native := P.base (tA_b7 (label w) (label y) (label x) (label u)
    (label_ne hxy.symm) (label_ne hy.symm) (label_ne hx.symm)
    (fresh y ((le_max_right x y).trans (le_max_left _ _)))
    (fresh x ((le_max_left x y).trans (le_max_left _ _)))
    (fresh u (le_max_right _ _)))
  have converted := ((Ctx.thm ((logic P).existsIff (label x) (encode_equality P y x))).iffMpr
    (.thm native)).empty
  exact ((Ctx.thm ((codeMap P).ex x (ceqv y x))).iffMpr (.thm converted)).empty

/-- The internal target validates the portable equality and atomic-vacuity
interface used by the Foundation derivation compiler. -/
noncomputable def eqLogic (P : Extension V) : EqLogic V where
  toLogic := (codeMap P).logic
  E := ceqv
  ok x := x ≠ rlab 0
  witness x y hxy hx hy := equality_witness P x y hxy hx hy
  eVac a b c hca hcb _ _ hc := equality_vacuous P a b c hca hcb hc
  memVac a b c hca hcb := membership_vacuous P a b c hca hcb
  eSymm a b _ _ := equality_symm P a b
  eTrans a b d _ _ _ := equality_trans P a b d


/-- Recoding preserves ordinary arithmetic definability, including parameters. -/
theorem encoded_defined (P : Extension V)
    (defined : ℒₒᵣ-predicate (fun x : V => P.Prov (label x))) :
    ℒₒᵣ-predicate (fun p : V => P.Prov (encode p)) := by
  letI := defined
  have function : ℒₒᵣ-function₁ (CGB2Recode.recode (V := V)) := inferInstance
  exact Language.DefinablePred.comp (P := fun x : V => P.Prov (label x)) function

/-- A definable native extension is a legitimate target of the internal
Foundation proof compiler, also in nonstandard models of PA. -/
noncomputable def intLogic (P : Extension V)
    (defined : ℒₒᵣ-predicate (fun x : V => P.Prov (label x))) : IntLogic V (FFL.FirstOrder.Semiformula ℒₒᵣ V 1) where
  D := Classical.choose (encoded_defined P defined).definable
  S := eqLogic P
  codes_eq := rfl
  prov_iff x := (Classical.choose_spec (encoded_defined P defined).definable ![x]).symm
  E_eq _ _ := rfl
  ok_iff _ := Iff.rfl

/-- Actual internal derivations, not merely standard finite derivations, are
compiled into the chosen native extension. -/
theorem refutation (P : Extension V)
    (defined : ℒₒᵣ-predicate (fun x : V => P.Prov (label x)))
    (U : Theory ℒₛₑₜ) [U.Δ₁]
    (axioms : ∀ p ∈ U.Δ₁Class (V := V), ∀ m, P.Prov (encode (chiS m p)))
    (proof : Bootstrapping.Provable U (^⊥ : V)) : P.Prov (cFA (PAM V)) := by
  let L := intLogic P defined
  have internalAxioms : ∀ p ∈ U.Δ₁Class (V := V), ∀ m, L.T.Prov (chiS m p) := by
    intro p hp m
    exact (L.pr_iff _).mpr (axioms p hp m)
  have contradiction := (L.pr_iff _).mp (refutation_tr L U internalAxioms proof)
  change P.Prov (encode 1) at contradiction
  simpa only [encode_one] using contradiction

end OpenTuring.Calculus.CGB2.Proof.Tait
