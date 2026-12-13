module
public import I0_387.Arithmetic.ProofCommands
public import OpenTuring.Calculus.CommandPackets
public import OpenTuring.Search.Arithmetic.CounterExpressions

@[expose] public section

namespace I0_387Native.ProofCommands

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal
open OpenTuring.Calculus.ProofCommands
open OpenTuring.Search.CounterExpressions
open OpenTuring.Calculus.SevenHead.Generic (Codes)
open OpenTuring.Calculus.TaggedExpressions
open I0_387.Source

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def tag (n : Nat) (a b : (CounterExpr 9)) : (CounterExpr 9) := .add (.scaled 4 (.pair b a)) (.number n)

def codes : Codes (CounterExpr 9) := ⟨tag 0, tag 1, tag 3, tag 2, .number 1⟩

def storeExpression (top stack operand cache : (CounterExpr 9)) : (CounterExpr 9) :=
  .pair (.number 1) (.pair top (.pair stack (.pair operand cache)))

noncomputable def storeCode (s : ProofStore V) : V := cantor 1 (cantor s.top (cantor s.stack (cantor s.operand s.cache)))

noncomputable def storeDecode (n : V) : ProofStore V :=
  let values := cantorRight n
  let rest := cantorRight values
  let final := cantorRight rest
  ⟨cantorLeft values, cantorLeft rest, cantorLeft final, cantorRight final⟩

theorem storeCode_nonzero (s : ProofStore V) : storeCode s ≠ 0 := by
  intro zero
  exact Arithmetic.one_ne_zero (cantor_injective (zero.trans (cantor_zero (V := V)).symm)).1

@[simp] theorem storeDecode_code (s : ProofStore V) : storeDecode (storeCode s) = s := by
  cases s
  simp [storeDecode, storeCode]

noncomputable def resultCode (out : Option (ProofStore V)) : V := (out.map storeCode).getD 0

def packetExpression (C : CalculusConfig) : (CounterExpr 9) :=
  let selector : (CounterExpr 9) := .input 0
  let a : (CounterExpr 9) := .input 1
  let fields : (CounterExpr 9) := .input 2
  let top : (CounterExpr 9) := .input 3
  let stack : (CounterExpr 9) := .input 4
  let cache : (CounterExpr 9) := .input 5
  let mode : (CounterExpr 9) := .input 6
  let zero : (CounterExpr 9) := .number 0
  let b : (CounterExpr 9) := .add cache (.first fields)
  let formula : (CounterExpr 9) := .first (.second fields)
  let template := CodedAX.presentation (NativeRules.constructors codes) C.order
    (.number C.choiceCode) (.number C.rankCode)
  let heads := template.heads a b mode formula
  let bundle : (CounterExpr 9) := .ifEqual mode a zero (.ifEqual mode b zero (template.bundle a b mode))
  let saved : (CounterExpr 9) := .pair (tag 2 a cache) (.pair top stack)
  let ax := storeExpression bundle (heads.foldr CounterExpr.pair saved) zero zero
  let extra := storeExpression (.number C.rankCode)
    (.pair (.number C.choiceCode) (.pair top stack)) zero zero
  let nip : (CounterExpr 9) := .ifEqual cache (.number 1) zero (storeExpression top (.second stack) a (.first stack))
  let drop := storeExpression cache (.pair top stack) a cache
  let mp : (CounterExpr 9) := .ifEqual cache (tag 0 top a) (storeExpression a (.pair zero stack) a zero)
    (storeExpression zero stack a zero)
  .ifEqual selector zero mp (.ifEqual selector (.number 1) drop
    (.ifEqual selector (.number 2) nip (.ifEqual selector (.number 3) extra ax)))

noncomputable def inputs (packet store : V) : Fin 9 → V :=
  let selector := cantorLeft packet
  let rest := cantorRight packet
  let s := storeDecode store
  ![selector, s.operand + cantorLeft rest, cantorRight rest, s.top, s.stack, s.cache, selector - 4, 0, 0]

/-- Execute one packet in the model's coded proof store. Zero records an
authorized NIP halt and is absorbing through the rest of a word. -/
noncomputable def packetStep (C : CalculusConfig) (packet store : V) : V :=
  if store = 0 then 0 else (packetExpression C).modelEval (inputs packet store)

variable {C : CalculusConfig}

@[simp] theorem packetStep_zero (packet : V) : packetStep C packet 0 = 0 := by simp [packetStep]

private theorem eval_fold (input : Fin 9 → V) (words : List (CounterExpr 9)) (base : (CounterExpr 9)) :
    (words.foldr CounterExpr.pair base).modelEval input =
      (words.map (·.modelEval input)).foldr cantor (base.modelEval input) := by
  induction words with
  | nil => rfl
  | cons a rest ih => simp only [List.foldr_cons, List.map_cons, CounterExpr.modelEval, ih]

theorem packetStep_pack (cmd : Command V) (tail : V) (s : ProofStore V) :
    packetStep C (packModelCommand cmd tail) (storeCode s) = resultCode (execute C cmd s) := by
  rw [packetStep, ite_eq_right (storeCode_nonzero s)]
  simp only [inputs, storeDecode_code]
  have two : (2 : V) ≠ 0 ∧ (2 : V) ≠ 1 := by norm_num
  have three : (3 : V) ≠ 0 ∧ (3 : V) ≠ 1 ∧ (3 : V) ≠ 2 := by norm_num
  cases cmd with
  | mp arg =>
    simp [packetExpression, tag, storeExpression, CounterExpr.modelEval, packModelCommand,
      storeCode, resultCode, execute, OpenTuring.Search.CounterExpressions.modelTag] <;> split <;> rfl
  | drop arg =>
    simp [packetExpression, storeExpression, CounterExpr.modelEval, packModelCommand, storeCode, resultCode, execute]
  | nip arg =>
    by_cases hit : s.cache = 1 <;>
      simp [packetExpression, storeExpression, CounterExpr.modelEval, packModelCommand, storeCode, resultCode,
        execute, two, hit] <;> rfl
  | extra arg =>
    simp [packetExpression, storeExpression, CounterExpr.modelEval, packModelCommand, storeCode, resultCode, execute, three]
  | ax mode arg y f =>
    have bound : (4 : V) ≤ mode + 4 := by
      simpa only [zero_add, add_zero, add_comm] using add_le_add_right (show (0 : V) ≤ mode by simp) (4 : V)
    have wide (n : Nat) (small : n < 4) : mode + 4 ≠ (n : V) :=
      ne_of_gt ((Nat.cast_lt.mpr small).trans_le bound)
    have modeZero : mode + 4 ≠ 0 := by simpa only [Nat.cast_zero] using wide 0 (by decide)
    have modeOne : mode + 4 ≠ 1 := by simpa only [Nat.cast_one] using wide 1 (by decide)
    have modeTwo : mode + 4 ≠ 2 := by simpa only [Nat.cast_ofNat] using wide 2 (by decide)
    have modeThree : mode + 4 ≠ 3 := by simpa only [Nat.cast_ofNat] using wide 3 (by decide)
    cases order : C.order <;> simp [packetExpression, storeExpression, CounterExpr.modelEval, packModelCommand, storeCode, resultCode,
      execute, axioms, axiomEncoding, CodedAX.presentation, NativeRules.constructors, ArithmeticCalculus.constructors,
      axHeads, axGuard, AX.heads, AX.reorder, AX.factors, AX.oldBundle, AX.newBundle, AX.subset, AX.ex, AX.conj, AX.neg, eval_fold, codes, tag, OpenTuring.Calculus.TaggedExpressions.modelCodes, OpenTuring.Search.CounterExpressions.modelTag,
      order, modeZero, modeOne, modeTwo, modeThree,
      add_tsub_cancel_right, ite_or, ite_eq_left, ite_eq_right]

private theorem input_definable {k : Nat} (packet store : (Fin k → V) → V)
    (dp : 𝚺ᴬ₁.DefinableFunction (V := V) packet) (ds : 𝚺ᴬ₁.DefinableFunction (V := V) store) (i : Fin 9) :
    𝚺ᴬ₁.DefinableFunction (V := V) (fun v => inputs (packet v) (store v) i) := by
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [inputs, storeDecode] <;> definability

theorem packetStep_definable (C : CalculusConfig) {k : Nat} (packet store : (Fin k → V) → V)
    (dp : 𝚺ᴬ₁.DefinableFunction (V := V) packet) (ds : 𝚺ᴬ₁.DefinableFunction (V := V) store) :
    𝚺ᴬ₁.DefinableFunction (V := V) (fun v => packetStep C (packet v) (store v)) :=
  arithmeticCompare_defined store (fun _ => 0) (fun _ => 0)
    (fun v => (packetExpression C).modelEval (inputs (packet v) (store v))) ds
    (Bounding.HierarchySymbol.DefinableFunction.const 0) (Bounding.HierarchySymbol.DefinableFunction.const 0)
    (counterExpr_modelEval_defined (packetExpression C) _ (input_definable packet store dp ds))

end I0_387Native.ProofCommands
