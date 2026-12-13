module
public import I0_387.Source.Hilbert
public import I0_387.Source.CalculusConfig
public import OpenTuring.Calculus.TaggedExpressions.Transpose
public import OpenTuring.Calculus.SevenHead.Generic.Equality
public import OpenTuring.Calculus.SevenHead.Internal.Tait.EffectiveTheory

/-! Read the shared sequent compiler's formula codes in the native proof books. -/
@[expose] public section
namespace I0_387Native.CalculusConfig
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.SevenHead.Generic OpenTuring.Internal OpenTuring.Internal.Tait
open OpenTuring.Calculus.TaggedExpressions OpenTuring.Calculus.TaggedExpressions.Transpose
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (C : CalculusConfig)

def recodedDef (C : CalculusConfig) : 𝚺ᴬ₁.Semisentence 1 :=
  .mkSigma “p. ∃ q, !recodeDef q p ∧ !(proofDef C) q”

theorem recoded_eval (p : V) : (recodedDef C).val.Evalb ![p] ↔ C.Prov (recode p) := by
  have rd (x y : V) : recodeDef.val.Eval (x :> fun _ : Fin 1 => y) Empty.elim ↔ x = recode y := by
    simpa only [Matrix.vec_single_eq_const] using recode_eval x y
  have pr (x : V) : (proofDef C).val.Eval (fun _ : Fin 1 => x) Empty.elim ↔ C.Prov x := by
    simpa only [Matrix.vec_single_eq_const] using C.proofDef_eval x
  simp [recodedDef, rd, pr, Matrix.comp_vecCons', Function.comp_def]

noncomputable def translatedLogic : Logic V where
  toCodes := codes
  Prov p := C.Prov (recode p)
  mp {a b} ha hab := (C.rules (V := V)).implies ha (by simpa [rules, ArithmeticCalculus.rules, modelCodes] using hab)
  gen x {a} ha := by simpa [rules, ArithmeticCalculus.rules, modelCodes] using (C.rules (V := V)).generalize x ha
  k a b := by simpa [rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, modelCodes, codes] using ((C.rules (V := V)).hilbert.k (recode a) (recode b))
  s a b c := by simpa [rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, modelCodes, codes] using ((C.rules (V := V)).hilbert.s (recode a) (recode b) (recode c))
  peirce a b := by simpa [rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, modelCodes, codes] using ((C.rules (V := V)).hilbert.peirce (recode a) (recode b))
  r2 x a b := by simpa [rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, modelCodes, codes] using ((C.rules (V := V)).hilbert.r2 x (recode a) (recode b))
  h1 x a := by
    simpa [rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, modelCodes, codes, Codes.head1, Codes.ex, Codes.neg] using ((C.rules (V := V)).hilbert.h1 x (recode a))
  universalVacuity x y a h := by
    simpa [rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, modelCodes, codes] using
      ((C.rules (V := V)).hilbert.universalVacuity x y (recode a)
        (by simpa [rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, modelCodes, codes] using h))

local notation "L" => C.translatedLogic (V := V)

private theorem equality_vac {a b c : V} (ca : c ≠ a) (cb : c ≠ b) :
    (L).Prov ((L).imp ((L).eq a b) ((L).all c ((L).eq a b))) := by
  simpa [translatedLogic, codes, rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, modelCodes]
    using (C.rules (V := V)).vac_eq ca cb

private theorem membership_vac {a b c : V} (ca : c ≠ a) (cb : c ≠ b) :
    (L).Prov ((L).imp ((L).mem a b) ((L).all c ((L).mem a b))) := by
  simpa [translatedLogic, codes, rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, modelCodes]
    using (C.rules (V := V)).vac_mem ca cb

private theorem equality_symm (a b : V) : (L).Prov ((L).imp ((L).eq a b) ((L).eq b a)) := by
  simpa [translatedLogic, codes, rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, modelCodes]
    using (C.rules (V := V)).eq_symm (fun x => ⟨x+1, (lt_add_one x).ne'⟩) a b

private theorem member_left (a b w : V) : (L).Prov ((L).imp ((L).eq a b) ((L).imp ((L).mem a w) ((L).mem b w))) := by
  simpa [translatedLogic, codes, rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, modelCodes]
    using (C.rules (V := V)).mem_left a b w

private theorem member_right (a b w : V) : (L).Prov ((L).imp ((L).eq a b) ((L).imp ((L).mem w a) ((L).mem w b))) := by
  simpa [translatedLogic, codes, rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, modelCodes]
    using (C.rules (V := V)).mem_right a b w

private theorem primitive_witness (x y : V) (xy : x ≠ y) :
    (L).Prov ((L).ex x ((L).eq y x)) := by
  have h := ((C.rules (V := V)).eqLogic (fun x => ⟨x+1,(lt_add_one x).ne'⟩) (fun _ => True)).witness x y xy trivial trivial
  simpa [translatedLogic, codes, rules, ArithmeticCalculus.rules, NativeHilbert.Rules.eqLogic,
    NativeHilbert.Rules.hilbert, modelCodes, Codes.ex, Codes.neg] using h

noncomputable def translatedEquality : EqLogic V :=
  (L).withExtensionalEquality (rlab 0) (fun x y xy hx hy => by
    let z : V := rlab 0
    have symm : (L).Ctx [(L).eq y x] ((L).eq x y) := .mp .head (.thm (equality_symm C y x))
    have inBack := (Logic.Ctx.mp symm (.thm (member_right C x y z))).deduction.empty
    have outBack := (Logic.Ctx.mp symm (.thm (member_left C x y z))).deduction.empty
    have ext := (L).ceq_of_membership (equality_vac C hy.symm hx.symm)
      (member_right C y x z) inBack (member_left C y x z) outBack
    exact (L).mp (primitive_witness C x y xy) ((L).existsMono x ext))
    (fun _ _ _ ca cb => by exact membership_vac C ca cb)

noncomputable def compilerLogic : IntLogic V where
  D := recodedDef C
  S := C.translatedEquality
  codes_eq := rfl
  prov_iff p := (recoded_eval C p).symm
  E_eq _ _ := rfl
  ok_iff _ := Iff.rfl

/-- The effective Foundation presentation of the sentences this calculus proves. -/
noncomputable abbrev searchedTheory := effectiveTheory (recodedDef C)

open FFL.FirstOrder.Arithmetic.Bootstrapping in
theorem searched_refutation_iff : Bootstrapping.Provable C.searchedTheory (^⊥ : V) ↔
    C.Prov (1 : V) := by
  simpa only [searchedTheory, compilerLogic, recode_false] using (C.compilerLogic (V := V)).effective_refutation_iff.trans
    (recoded_eval C 1)

theorem searched_consistent_iff : Consistent C.searchedTheory ↔ ¬C.Prov (1 : Nat) := by
  rw [consistent_iff_unprovable_bot]
  apply not_congr
  rw [← FFL.FirstOrder.Arithmetic.Bootstrapping.provable_iff_provable, Sentence.quote_falsum]
  exact C.searched_refutation_iff

end I0_387Native.CalculusConfig
