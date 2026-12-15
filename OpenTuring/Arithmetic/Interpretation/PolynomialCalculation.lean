module
public import OpenTuring.Arithmetic.Interpretation.NumeralMultiplication
public import OpenTuring.FirstOrder.ClosedQuotation

/-! Calculations for fixed arithmetic expressions at arbitrary internal
numeric arguments. The expression recursion is on ordinary finite syntax;
the numeral arguments and the produced derivations belong to the ambient
arithmetic model and need not be standard. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation.NumeralPrinter.Polynomial
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open OpenTuring.FirstOrder.InternalQuantifiers
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment
open scoped OpenTuring.Arithmetic.Interpretation.ProofTactics

variable {Target : Language} [Target.Encodable] [Target.LORDefinable]
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable [OpenTuring.FirstOrder.RelationalLanguage Target V]

noncomputable def instantiate {k : Nat} (arguments : Fin k → Bootstrapping.Term V Target) :
    ArithmeticSemiterm Empty k → Bootstrapping.Term V ℒₒᵣ
  | .bvar i => lv (arguments i)
  | .fvar i => i.elim
  | .func .zero _ => 𝕹 0
  | .func .one _ => 𝕹 1
  | .func .add terms => instantiate arguments (terms 0) + instantiate arguments (terms 1)
  | .func .mul terms => instantiate arguments (terms 0) * instantiate arguments (terms 1)

@[simp] theorem instantiate_shift {k : Nat} (arguments : Fin k → Bootstrapping.Term V Target)
    (term : ArithmeticSemiterm Empty k) :
    (instantiate arguments term).shift = instantiate (fun i => (arguments i).shift) term := by
  induction term with
  | bvar i => simp [instantiate]
  | fvar i => exact i.elim
  | func f terms ih => cases f <;> simp [instantiate,ih]

theorem instantiate_quote {k : Nat} (arguments : Fin k → Bootstrapping.Term V Target)
    (term : ArithmeticSemiterm Empty k) :
    instantiate arguments term =
      (⌜term⌝ : Bootstrapping.Semiterm V ℒₒᵣ k).subst (fun i => lv (arguments i)) := by
  induction term with
  | bvar i => simp [instantiate]
  | fvar i => exact i.elim
  | func f terms ih =>
    cases f <;> simp [instantiate,ih]
    · exact (FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.zero_eq (V := V) (n := 0) ![]).symm
    · exact (FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.one_eq (V := V) (n := 0) ![]).symm
    · exact (FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.add_eq
        ![(⌜terms 0⌝ : Bootstrapping.Semiterm V ℒₒᵣ k).subst (fun i => lv (arguments i)),
          (⌜terms 1⌝ : Bootstrapping.Semiterm V ℒₒᵣ k).subst (fun i => lv (arguments i))]).symm
    · exact (FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.mul_eq
        ![(⌜terms 0⌝ : Bootstrapping.Semiterm V ℒₒᵣ k).subst (fun i => lv (arguments i)),
          (⌜terms 1⌝ : Bootstrapping.Semiterm V ℒₒᵣ k).subst (fun i => lv (arguments i))]).symm

variable (ι : Interp Target)

noncomputable abbrev numeralAt (marker : Bootstrapping.Term V Target) (number : V)
    (value : Bootstrapping.Term V Target) : Bootstrapping.Formula V Target :=
  (gr ι marker (𝕹 number)).subst ![value]

noncomputable abbrev graphAt (marker : Bootstrapping.Term V Target)
    (term : Bootstrapping.Term V ℒₒᵣ) (value : Bootstrapping.Term V Target) :
    Bootstrapping.Formula V Target := (gr ι marker term).subst ![value]

@[simp] theorem numeralAt_shift (marker value : Bootstrapping.Term V Target) (number : V) :
    (numeralAt ι marker number value).shift = numeralAt ι marker.shift number value.shift := by
  simp [numeralAt,Bootstrapping.Semiformula.shift_substs]

@[simp] theorem graphAt_shift (marker value : Bootstrapping.Term V Target)
    (term : Bootstrapping.Term V ℒₒᵣ) :
    (graphAt ι marker term value).shift = graphAt ι marker.shift term.shift value.shift := by
  simp [graphAt,Bootstrapping.Semiformula.shift_substs]

theorem graphAt_variable (marker argument output : Bootstrapping.Term V Target) :
    graphAt ι marker (lv argument) output =
      (⌜ι.eq⌝ : Bootstrapping.Semiformula V Target 3).subst ![marker,output,argument] := by
  have result := gr_subst₂ ι marker (Bootstrapping.Semiterm.bvar 0) output argument
  simpa [graphAt,gr_bvar,Bootstrapping.Semiformula.substs_substs] using result.symm

variable {ι}

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
theorem prop_variable {T : InternalTheory V Target}
    {C A B E : Bootstrapping.Formula V Target}
    (input : T ⊢ C 🡒 A) (equal : T ⊢ B 🡒 A 🡒 E) : T ⊢ C 🡒 B 🡒 E := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  have c : [B,C] ⊢[T] C := Entailment.FiniteContext.by_axm₁
  have b : [B,C] ⊢[T] B := Entailment.FiniteContext.by_axm₀
  exact Entailment.FiniteContext.of' equal ⨀ b ⨀ (Entailment.FiniteContext.of' input ⨀ c)

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
theorem prop_binary {T : InternalTheory V Target}
    {A B C D X Y O : Bootstrapping.Formula V Target}
    (left : T ⊢ C 🡒 A 🡒 X) (right : T ⊢ C 🡒 B 🡒 Y)
    (operation : T ⊢ A 🡒 B 🡒 D 🡒 O) :
    T ⊢ A 🡒 B 🡒 C 🡒 D 🡒 ((X ⋏ Y) ⋏ O) := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  have a : [D,C,B,A] ⊢[T] A := Entailment.FiniteContext.by_axm (by simp)
  have b : [D,C,B,A] ⊢[T] B := Entailment.FiniteContext.by_axm (by simp)
  have c : [D,C,B,A] ⊢[T] C := Entailment.FiniteContext.by_axm₁
  have d : [D,C,B,A] ⊢[T] D := Entailment.FiniteContext.by_axm₀
  exact Entailment.K_intro
    (Entailment.K_intro (Entailment.FiniteContext.of' left ⨀ c ⨀ a)
      (Entailment.FiniteContext.of' right ⨀ c ⨀ b))
    (Entailment.FiniteContext.of' operation ⨀ a ⨀ b ⨀ d)

variable {P : Semisentence Target 1} {U : Theory Target} [U.Δ₁]
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := Target)

theorem calculate (predicates : PredicateFacts ι P U) (existence : ExistenceFacts ι P U)
    (functions : FunctionFacts ι P U) (adds : AdditionFacts ι P U)
    (muls : MultiplicationFacts ι P U) {k : Nat} (term : ArithmeticSemiterm Empty k)
    (numbers : Fin k → V) (condition : Bootstrapping.Formula V Target)
    (marker : Bootstrapping.Term V Target) (arguments : Fin k → Bootstrapping.Term V Target)
    (inputs : ∀ i, U.internalize V ⊢ condition 🡒 numeralAt ι marker (numbers i) (arguments i))
    (output : Bootstrapping.Term V Target) :
    U.internalize V ⊢ condition 🡒 numeralAt ι marker (term.val numbers Empty.elim) output 🡒
      graphAt ι marker (instantiate arguments term) output := by
  induction term generalizing condition marker arguments output with
  | bvar i =>
    rw [instantiate,graphAt_variable]
    have equality := TProof.specialize₂! (functional predicates functions marker (numbers i))
      (arguments i) output
    nrm at equality
    exact prop_variable (inputs i) equality
  | fvar i => exact i.elim
  | func symbol terms ih =>
    cases symbol with
    | zero =>
      change U.internalize V ⊢ condition 🡒 numeralAt ι marker 0 output 🡒
        numeralAt ι marker 0 output
      cl_prover
    | one =>
      change U.internalize V ⊢ condition 🡒 numeralAt ι marker 1 output 🡒
        numeralAt ι marker 1 output
      cl_prover
    | add =>
      change U.internalize V ⊢ condition 🡒
        numeralAt ι marker ((terms 0).val numbers Empty.elim + (terms 1).val numbers Empty.elim) output 🡒
          graphAt ι marker (instantiate arguments (terms 0) + instantiate arguments (terms 1)) output
      refine ?_ ⨀ exists_value predicates existence marker ((terms 0).val numbers Empty.elim) ⨀
        exists_value predicates existence marker ((terms 1).val numbers Empty.elim)
      unfold valueFormula graphAt numeralAt
      apply exs_imp!
      nrm
      apply exs_imp_ctx!
      nrm
      refine imp_exs₂_of₄! (&'0) (&'1) ?_
      nrm
      have shiftedInputs (i : Fin k) := TProof.shift! (TProof.shift! (inputs i))
      simp only [Bootstrapping.Semiformula.shift_imp,numeralAt_shift] at shiftedInputs
      have left := ih 0 condition.shift.shift marker.shift.shift
        (fun i => (arguments i).shift.shift) shiftedInputs (&'1)
      have right := ih 1 condition.shift.shift marker.shift.shift
        (fun i => (arguments i).shift.shift) shiftedInputs (&'0)
      have operation := TProof.specialize₃!
        (addition predicates functions adds marker.shift.shift
          ((terms 0).val numbers Empty.elim) ((terms 1).val numbers Empty.elim))
        output.shift.shift (&'0) (&'1)
      nrm at operation
      exact prop_binary left right operation
    | mul =>
      change U.internalize V ⊢ condition 🡒
        numeralAt ι marker ((terms 0).val numbers Empty.elim * (terms 1).val numbers Empty.elim) output 🡒
          graphAt ι marker (instantiate arguments (terms 0) * instantiate arguments (terms 1)) output
      refine ?_ ⨀ exists_value predicates existence marker ((terms 0).val numbers Empty.elim) ⨀
        exists_value predicates existence marker ((terms 1).val numbers Empty.elim)
      unfold valueFormula graphAt numeralAt
      apply exs_imp!
      nrm
      apply exs_imp_ctx!
      nrm
      refine imp_exs₂_of₄! (&'0) (&'1) ?_
      nrm
      have shiftedInputs (i : Fin k) := TProof.shift! (TProof.shift! (inputs i))
      simp only [Bootstrapping.Semiformula.shift_imp,numeralAt_shift] at shiftedInputs
      have left := ih 0 condition.shift.shift marker.shift.shift
        (fun i => (arguments i).shift.shift) shiftedInputs (&'1)
      have right := ih 1 condition.shift.shift marker.shift.shift
        (fun i => (arguments i).shift.shift) shiftedInputs (&'0)
      have operation := TProof.specialize₃!
        (multiplication predicates existence functions adds muls marker.shift.shift
          ((terms 0).val numbers Empty.elim) ((terms 1).val numbers Empty.elim))
        output.shift.shift (&'0) (&'1)
      nrm at operation
      exact prop_binary left right operation

end OpenTuring.Arithmetic.Interpretation.NumeralPrinter.Polynomial
