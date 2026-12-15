module
public import OpenTuring.RegisterMachine.CantorStack
public import OpenTuring.Encoding.Postfix
public import OpenTuring.Encoding.Pairing.Cantor.Stack
public import OpenTuring.Search.CounterExpressions

/-! Compile partial postfix evaluation to register walks. Each instruction
block is certified at the supplied labels; continuation addresses and the
initial saved-stack exterior are unrestricted. Cutting the program before
the first use of W preserves every certified block. -/
@[expose] public section
namespace OpenTuring.RegisterMachine.CantorStack.Postfix
open OpenTuring.RegisterMachine.Macros
open OpenTuring.Encoding.Pairing OpenTuring.Search.CounterExpressions

inductive Symbol where
  | rank | parameter | cache | zero | successor | apply
  deriving DecidableEq, Repr

def Symbol.letter : Symbol → Encoding.Postfix.Token (CounterExpr 3) Unit Unit
  | .rank => .value (.input 0)
  | .parameter => .value (.input 1)
  | .cache => .value (.input 2)
  | .zero => .value (.number 0)
  | .successor => .unary ()
  | .apply => .binary ()

def Symbol.token (r b c : Nat) : Symbol → OpenTuring.Encoding.Postfix.Token Nat Unit Unit
  | .rank => .value r
  | .parameter => .value b
  | .cache => .value c
  | .zero => .value 0
  | .successor => .unary ()
  | .apply => .binary ()

variable {Label : Type u} (label : Nat → Label)

abbrev CodeAt (pc : Nat) (symbol : Symbol) (finish : Nat)
    (execution : Program Register Label) : Prop :=
  match symbol with
  | .rank => PushAt label pc (some 2) finish execution
  | .parameter => PushAt label pc (some 3) finish execution
  | .cache => PushAt label pc (some 4) finish execution
  | .zero => PushAt label pc none finish execution
  | .successor => execution (label pc) = .inc 1 (label finish)
  | .apply => StarAt label pc finish execution

instance [DecidableEq Label] (pc : Nat) (symbol : Symbol) (finish : Nat) (execution : Program Register Label) :
    Decidable (CodeAt label pc symbol finish execution) := by
  cases symbol <;> unfold CodeAt <;> infer_instance

/-- At startup the final register is still absent. -/
def cold (program : Program Register Label) : Program Register Label :=
  program.guardRegisters (fun r => decide (r.val < 7))

variable {label} {execution : Program Register Label}

theorem codeAt_cold {pc finish : Nat} {symbol : Symbol}
    (code : CodeAt label pc symbol finish execution) :
    CodeAt label pc symbol finish (cold execution) := by
  cases symbol <;>
    simpa (disch := decide) [CodeAt, PushAt, PairAt, StarAt, UnpairAt, MoveAt, CopyAt,
      PairCode, UnpairCode, cold, Program.guardRegisters] using code

/-- The top is held directly in T, with the remaining values encoded in S.
The exterior is an arbitrary Nat, not an assumed canonical empty encoding. -/
def registers (r b c w : Nat) (stack : List Nat) (exterior : Nat) : Register → Nat :=
  bank 0 (stack.headD 0) r b c 0 (Cantor.pack stack.tail exterior) w

/-- Every successful token evaluation has the corresponding exact native run. -/
theorem token_walk {pc finish : Nat} {symbol : Symbol} (code : CodeAt label pc symbol finish execution)
    (r b c w exterior : Nat) {stack output : List Nat} (nonempty : stack ≠ [])
    (evaluated : OpenTuring.Encoding.Postfix.step (fun _ : Unit => fun x : Nat => x + 1)
      (fun _ : Unit => taggedNat 2 0) (symbol.token r b c) stack = some output) :
    output ≠ [] ∧ Walk execution ⟨label pc, registers r b c w stack exterior⟩
      ⟨label finish, registers r b c w output exterior⟩ := by
  cases stack with
  | nil => exact (nonempty rfl).elim
  | cons top rest =>
    cases symbol with
    | rank =>
      cases evaluated
      exact ⟨by simp, push_r code top r b c (Cantor.pack rest exterior) w⟩
    | parameter =>
      cases evaluated
      exact ⟨by simp, push_b code top r b c (Cantor.pack rest exterior) w⟩
    | cache =>
      cases evaluated
      exact ⟨by simp, push_c code top r b c (Cantor.pack rest exterior) w⟩
    | zero =>
      cases evaluated
      exact ⟨by simp, push_zero code top r b c (Cantor.pack rest exterior) w⟩
    | successor =>
      cases evaluated
      refine ⟨by simp, ?_⟩
      have step := Walk.inc code (bank 0 top r b c 0 (Cantor.pack rest exterior) w)
      have value : bank 0 top r b c 0 (Cantor.pack rest exterior) w 1 = top := rfl
      rw [value, set_T] at step
      exact step
    | apply =>
      cases rest with
      | nil => contradiction
      | cons operand rest =>
        cases evaluated
        exact ⟨by simp, star code top r b c operand (Cantor.pack rest exterior) w⟩

/-- Each item gives a token and its continuation address. -/
abbrev Script := List (Symbol × Nat)

variable (label)

def Script.Code (script : Script) (pc finish : Nat)
    (execution : Program Register Label) : Prop :=
  match script with
  | [] => pc = finish
  | (symbol, next) :: ops => CodeAt label pc symbol next execution ∧ Script.Code ops next finish execution

instance scriptCodeDecidable [DecidableEq Label] : (script : Script) → (pc finish : Nat) →
    (execution : Program Register Label) → Decidable (Script.Code label script pc finish execution)
  | [], pc, finish, _ => inferInstanceAs (Decidable (pc = finish))
  | item :: script, pc, finish, execution =>
      @instDecidableAnd (CodeAt label pc item.1 item.2 execution) (Script.Code label script item.2 finish execution)
        inferInstance (scriptCodeDecidable script item.2 finish execution)

variable {label}

theorem Script.code_cold {script : Script} {pc finish : Nat} (code : Script.Code label script pc finish execution) :
    Script.Code label script pc finish (cold execution) := by
  induction script generalizing pc with
  | nil => exact code
  | cons item script ih => exact ⟨codeAt_cold code.1, ih code.2⟩

def Script.tokens (script : Script) (r b c : Nat) :
    List (OpenTuring.Encoding.Postfix.Token Nat Unit Unit) :=
  script.map (fun item => item.1.token r b c)

/-- Composing arbitrary many certified macros commutes with partial postfix
execution and retains the complete caller frame. -/
theorem script_walk {script : Script} {pc finish : Nat} (code : Script.Code label script pc finish execution)
    (r b c w exterior : Nat) {stack output : List Nat} (nonempty : stack ≠ [])
    (evaluated : OpenTuring.Encoding.Postfix.run (fun _ : Unit => fun x : Nat => x + 1)
      (fun _ : Unit => taggedNat 2 0) (Script.tokens script r b c) stack = some output) :
    output ≠ [] ∧ Walk execution ⟨label pc, registers r b c w stack exterior⟩
      ⟨label finish, registers r b c w output exterior⟩ := by
  induction script generalizing pc stack with
  | nil =>
      cases code
      cases evaluated
      exact ⟨nonempty, Walk.refl _⟩
  | cons item script ih =>
      change CodeAt label pc item.1 item.2 execution ∧ Script.Code label script item.2 finish execution at code
      change (OpenTuring.Encoding.Postfix.step (fun _ : Unit => fun x : Nat => x + 1)
        (fun _ : Unit => taggedNat 2 0) (item.1.token r b c) stack).bind
          (OpenTuring.Encoding.Postfix.run (fun _ : Unit => fun x : Nat => x + 1)
            (fun _ : Unit => taggedNat 2 0) (Script.tokens script r b c)) = some output at evaluated
      cases first : OpenTuring.Encoding.Postfix.step (fun _ : Unit => fun x : Nat => x + 1)
          (fun _ : Unit => taggedNat 2 0) (item.1.token r b c) stack with
      | none => simp only [first, Option.bind_none] at evaluated; contradiction
      | some middle =>
          simp only [first, Option.bind_some] at evaluated
          obtain ⟨middleNonempty, prefixRun⟩ := token_walk code.1 r b c w exterior nonempty first
          obtain ⟨outputNonempty, suffixRun⟩ := ih code.2 middleNonempty evaluated
          exact ⟨outputNonempty, prefixRun.trans suffixRun⟩

end OpenTuring.RegisterMachine.CantorStack.Postfix
