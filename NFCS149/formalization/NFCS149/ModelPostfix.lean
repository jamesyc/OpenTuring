module

public import OpenTuring.Arithmetic.Model.PA.Packing
public import NFCS149.ModelRegisterMacros
public import NFCS149.PostfixData
public import OpenTuring.Search.Arithmetic.ModelCounterExpressions
public import OpenTuring.Calculus.BinaryImplication.Model

/-! The literal postfix certificates execute over arbitrary PA-model values.
The script is finite syntax; its rank, parameter, cache, and encoded exterior
are unrestricted elements of the model. No standardness assumption is used.
-/

@[expose] public section
namespace NFCS149.ModelPostfix

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine
open OpenTuring.FirstOrder
open OpenTuring.RegisterMachine.ModelMacros OpenTuring.Encoding.Postfix
open OpenTuring.Search.CounterExpressions
open NFCS149.RegisterProgram NFCS149.ModelRegisterMacros
open NFCS149.RegisterMacros (label)
open NFCS149.Postfix (Symbol Script CodeAt)

variable {A : Type} [L_arith.Structure A]

noncomputable abbrev pack : List A → A → A := packListC

noncomputable abbrev atom (left right : A) : A :=
  OpenTuring.Calculus.BinaryImplication.Model.atom left right

def token (r b c : A) : Symbol → Token A Unit Unit
  | .rank => .value r
  | .parameter => .value b
  | .cache => .value c
  | .zero => .value (zeroA A)
  | .successor => .unary ()
  | .apply => .binary ()

def tokens (script : Script) (r b c : A) : List (Token A Unit Unit) :=
  script.map (fun item => token r b c item.1)

def inputs (r b c : A) : Fin 3 → A := ![r, b, c]

noncomputable def value (row : Calculus.Row) (r b c : A) : A :=
  (Calculus.expression row).evalModel (inputs r b c)

theorem token_map (symbol : Symbol) (r b c : A) :
    token r b c symbol = symbol.letter.map (CounterExpr.evalModel (inputs r b c)) := by
  cases symbol <;> rfl

noncomputable def registers (r b c w : A) (stack : List A) (exterior : A) : Register → A :=
  bank (zeroA A) (stack.headD (zeroA A)) r b c (zeroA A) (pack stack.tail exterior) w

variable (hPA : A ⊨ PA)
include hPA

theorem value_defined (row : Calculus.Row) {n : Nat}
    {r b c : (Fin n → A) → A}
    (hr : FiniteDefinableFunction L_arith A r)
    (hb : FiniteDefinableFunction L_arith A b)
    (hc : FiniteDefinableFunction L_arith A c) :
    FiniteDefinableFunction L_arith A (fun xs => value row (r xs) (b xs) (c xs)) := by
  refine CounterExpr.evalModel_defined hPA (Calculus.expression row)
    (fun xs => inputs (r xs) (b xs) (c xs)) ?_
  intro i
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases cases with h | h | h
  · have same : i = 0 := Fin.ext h
    subst i
    exact hr
  · have same : i = 1 := Fin.ext h
    subst i
    exact hb
  · have same : i = 2 := Fin.ext h
    subst i
    exact hc

theorem pack_map_defined {n : Nat} {Index : Type}
    (indices : List Index) (f : Index → (Fin n → A) → A)
    (df : ∀ i, FiniteDefinableFunction L_arith A (f i))
    {exterior : (Fin n → A) → A}
    (de : FiniteDefinableFunction L_arith A exterior) :
    FiniteDefinableFunction L_arith A
      (fun xs => pack (indices.map (fun i => f i xs)) (exterior xs)) :=
  pa_packListC_map_defined hPA indices f df de

theorem eval_successorExpr (env : Fin 3 → A) (x : Calculus.Expr) :
    (Calculus.successorExpr x).evalModel env = succA A (x.evalModel env) := by
  change addA A (x.evalModel env) (succA A (zeroA A)) = _
  rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]

theorem eval_atomExpr (env : Fin 3 → A) (x y : Calculus.Expr) :
    (Calculus.atomExpr x y).evalModel env = atom (x.evalModel env) (y.evalModel env) := by
  change addA A (mulA A (succA A (succA A (zeroA A)))
    (pairC A (y.evalModel env) (x.evalModel env))) (zeroA A) = _
  rw [(basicLaws_of_model hPA).add_zero, pa_succ_mul hPA, pa_succ_mul hPA,
    pa_zero_mul hPA, pa_zero_add hPA]
  rfl

theorem row_evaluates (row : Calculus.Row) (r b c : A) :
    run (fun _ : Unit => succA A) (fun _ : Unit => atom)
      (tokens (PostfixData.script row) r b c) [] = some [value row r b c] := by
  have evaluation := Calculus.literal_rows row
  rw [Calculus.evaluate?, PostfixData.letters_checked] at evaluation
  simp only [Option.bind_some] at evaluation
  have mapped := run_map (CounterExpr.evalModel (inputs r b c))
    (fun _ : Unit => Calculus.successorExpr) (fun _ : Unit => Calculus.atomExpr)
    (fun _ : Unit => succA A) (fun _ : Unit => atom)
    (fun _ x => eval_successorExpr hPA _ x) (fun _ x y => eval_atomExpr hPA _ x y)
    ((PostfixData.script row).map (fun item => item.1.letter)) []
  simpa only [List.map_nil, evaluation, Option.map_some, List.map_cons, List.map_map,
    Function.comp_def, tokens, token_map, value] using mapped

variable {execution : Program Register Label}

theorem token_continuation {pc finish : Nat} {symbol : Symbol}
    (code : CodeAt pc symbol finish execution) (r b c w exterior : A)
    {stack output : List A} (nonempty : stack ≠ [])
    (evaluated : step (fun _ : Unit => succA A) (fun _ : Unit => atom)
      (token r b c symbol) stack = some output) :
    output ≠ [] ∧ Continuation execution ⟨label pc, registers r b c w stack exterior⟩
      ⟨label finish, registers r b c w output exterior⟩ := by
  cases stack with
  | nil => exact (nonempty rfl).elim
  | cons top rest =>
    cases symbol with
    | rank =>
      cases evaluated
      exact ⟨by simp, push_r hPA code top r b c (pack rest exterior) w⟩
    | parameter =>
      cases evaluated
      exact ⟨by simp, push_b hPA code top r b c (pack rest exterior) w⟩
    | cache =>
      cases evaluated
      exact ⟨by simp, push_c hPA code top r b c (pack rest exterior) w⟩
    | zero =>
      cases evaluated
      exact ⟨by simp, push_zero hPA code top r b c (pack rest exterior) w⟩
    | successor =>
      cases evaluated
      refine ⟨by simp, ?_⟩
      have edge := Continuation.inc hPA code
        (bank (zeroA A) top r b c (zeroA A) (pack rest exterior) w)
      have read : bank (zeroA A) top r b c (zeroA A) (pack rest exterior) w 1 = top := rfl
      rw [read, set_T] at edge
      exact edge
    | apply =>
      cases rest with
      | nil => contradiction
      | cons operand rest =>
        cases evaluated
        exact ⟨by simp, star hPA code top r b c operand (pack rest exterior) w⟩

theorem script_continuation {script : Script} {pc finish : Nat}
    (code : NFCS149.Postfix.Script.Code script pc finish execution) (r b c w exterior : A)
    {stack output : List A} (nonempty : stack ≠ [])
    (evaluated : run (fun _ : Unit => succA A) (fun _ : Unit => atom)
      (tokens script r b c) stack = some output) :
    output ≠ [] ∧ Continuation execution ⟨label pc, registers r b c w stack exterior⟩
      ⟨label finish, registers r b c w output exterior⟩ := by
  induction script generalizing pc stack with
  | nil =>
    cases code
    cases evaluated
    exact ⟨nonempty, Continuation.refl hPA _⟩
  | cons item script ih =>
    change CodeAt pc item.1 item.2 execution ∧ NFCS149.Postfix.Script.Code script item.2 finish execution at code
    change (step (fun _ : Unit => succA A) (fun _ : Unit => atom)
      (token r b c item.1) stack).bind
        (run (fun _ : Unit => succA A) (fun _ : Unit => atom)
          (tokens script r b c)) = some output at evaluated
    cases first : step (fun _ : Unit => succA A) (fun _ : Unit => atom)
        (token r b c item.1) stack with
    | none => simp only [first, Option.bind_none] at evaluated; contradiction
    | some middle =>
      simp only [first, Option.bind_some] at evaluated
      obtain ⟨live, before⟩ := token_continuation hPA code.1 r b c w exterior nonempty first
      obtain ⟨outputLive, after⟩ := ih code.2 live evaluated
      exact ⟨outputLive, before.trans hPA after⟩

/-- Actual row-body calibration for unrestricted internal input codes. -/
theorem row_continuation (row : Calculus.Row) (top r b c stack w : A) :
    Continuation program
      ⟨label (PostfixData.entry row), bank (zeroA A) top r b c (zeroA A) stack w⟩
      ⟨label (PostfixData.finish row),
        bank (zeroA A) (value row r b c) r b c (zeroA A) (pairC A top stack) w⟩ := by
  have framed := run_frame (fun _ : Unit => succA A) (fun _ : Unit => atom)
    (tokens (PostfixData.script row) r b c) (row_evaluates hPA row r b c) [top]
  simp only [List.nil_append, List.cons_append] at framed
  exact (script_continuation hPA (PostfixData.code_checked row) r b c w stack
    (by simp : [top] ≠ []) framed).2

/-- Six retained row values, in their actual stack order. -/
noncomputable def six (r b c : A) : List A :=
  [.transitivity, .composition, .congruence, .extensional, .tester, .konst].map
    (fun row => value row r b c)

theorem six_pack_defined {n : Nat} {r b c exterior : (Fin n → A) → A}
    (hr : FiniteDefinableFunction L_arith A r)
    (hb : FiniteDefinableFunction L_arith A b)
    (hc : FiniteDefinableFunction L_arith A c)
    (he : FiniteDefinableFunction L_arith A exterior) :
    FiniteDefinableFunction L_arith A
      (fun xs => pack (six (r xs) (b xs) (c xs)) (exterior xs)) :=
  pack_map_defined hPA _ (fun row xs => value row (r xs) (b xs) (c xs))
    (fun row => value_defined hPA row hr hb hc) he

/-- All seven literal row bodies execute at unrestricted model-valued inputs. -/
theorem batch_continuation (top r b c stack w : A) :
    Continuation program ⟨label 30000, bank (zeroA A) top r b c (zeroA A) stack w⟩
      ⟨label 3000, bank (zeroA A) (value .cantorian r b c) r b c (zeroA A)
        (pack (six r b c) (pairC A top stack)) w⟩ := by
  refine (row_continuation hPA .konst top r b c stack w).trans hPA ?_
  refine (row_continuation hPA .tester _ r b c _ w).trans hPA ?_
  refine (row_continuation hPA .extensional _ r b c _ w).trans hPA ?_
  refine (row_continuation hPA .congruence _ r b c _ w).trans hPA ?_
  refine (row_continuation hPA .composition _ r b c _ w).trans hPA ?_
  refine (row_continuation hPA .transitivity _ r b c _ w).trans hPA ?_
  exact row_continuation hPA .cantorian _ r b c _ w

end NFCS149.ModelPostfix
