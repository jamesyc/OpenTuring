module
public import OpenTuring.Compiler.Source
public import OpenTuring.Compiler.Optimization
@[expose] public section

open OpenTuring

namespace OpenTuring.Compiler

variable {V : Type v} {Reg : Type u} [DecidableEq Reg]
variable [OfNat V 0] [OfNat V 1] [Add V] [Sub V] [DecidableEq V]

theorem Executes.deterministic {p : (Program Reg)} {s t u : (Store V Reg)} {out flow : Flow}
    (h : Executes p s out t) (k : Executes p s flow u) : out = flow ∧ t = u := by
  induction h generalizing flow u with
  | instruction op s =>
    cases k
    exact ⟨rfl, rfl⟩
  | leftExit first exit ih =>
    cases k with
    | leftExit next exit' =>
      obtain ⟨rfl, rfl⟩ := ih next
      rw [exit, Option.some.injEq] at exit'
      exact ⟨exit', rfl⟩
    | rightExit next _ _ | reenter next _ _ =>
      rw [(ih next).1] at exit
      contradiction
  | rightExit first second exit ihL ihR =>
    cases k with
    | leftExit next impossible =>
      rw [← (ihL next).1] at impossible
      contradiction
    | rightExit next right exit' =>
      obtain ⟨_, rfl⟩ := ihL next
      obtain ⟨rfl, rfl⟩ := ihR right
      rw [exit, Option.some.injEq] at exit'
      exact ⟨exit', rfl⟩
    | reenter next right _ =>
      obtain ⟨_, rfl⟩ := ihL next
      rw [(ihR right).1] at exit
      contradiction
  | reenter first second again ihL ihR ihAgain =>
    cases k with
    | leftExit next impossible =>
      rw [← (ihL next).1] at impossible
      contradiction
    | rightExit next right exit =>
      obtain ⟨_, rfl⟩ := ihL next
      rw [← (ihR right).1] at exit
      contradiction
    | reenter next right rest =>
      obtain ⟨_, rfl⟩ := ihL next
      obtain ⟨_, rfl⟩ := ihR right
      exact ihAgain rest

namespace Source

variable {s t after : (Store V Reg)} {r : Reg} {body : (Program Reg)} {out : Flow}

theorem dec_zero (h : s r = 0) : Executes (dec r) s (.escape 0) s := by
  simpa only [dec, Op.effect, h, ↓reduceIte] using Executes.instruction (.decNZ r) s

theorem dec_pos (h : s r ≠ 0) : Executes (dec r) s .normal (s.set r (s r - 1)) := by
  simpa only [dec, Op.effect, h, ↓reduceIte] using Executes.instruction (.decNZ r) s

theorem run_inc (r : Reg) (s : (Store V Reg)) : Executes (inc r) s .normal (s.set r (s r + 1)) :=
  .instruction _ _

theorem run_break (n : Nat) (s : (Store V Reg)) :
    Executes (break_ (n + 1)) s (.escape n) s := .instruction _ _

theorem run_continue (n : Nat) (s : (Store V Reg)) :
    Executes (continue_ n) s (.repeatAt n) s := .instruction _ _

theorem run_halt (s : (Store V Reg)) : Executes halt s .halt s := .instruction _ _

theorem then_normal {p q : (Program Reg)} (h : Executes p s .normal t) (k : Executes q t .normal after) :
    Executes (.seq p q) s .normal after := .rightExit h k rfl

theorem then_halt {p q : (Program Reg)} (h : Executes p s .normal t) (k : Executes q t .halt after) :
    Executes (.seq p q) s .halt after := .rightExit h k rfl

theorem decrementIfPositive_zero (h : s r = 0) : Executes (decrementIfPositive r body) s .normal s :=
  .leftExit (dec_zero h) rfl

theorem decrementIfPositive_pos_normal (h : s r ≠ 0) (run : Executes body (s.set r (s r - 1)) .normal t) :
    Executes (decrementIfPositive r body) s .normal t :=
  then_normal (dec_pos h) run

theorem decrementIfPositive_pos_halt (h : s r ≠ 0) (run : Executes body (s.set r (s r - 1)) .halt t) :
    Executes (decrementIfPositive r body) s .halt t :=
  then_halt (dec_pos h) run

theorem ifZeroElseDecrement_pos (h : s r ≠ 0) : Executes (ifZeroElseDecrement r body) s .normal (s.set r (s r - 1)) :=
  .leftExit (.rightExit (dec_pos h) (run_break 0 _) rfl) rfl

theorem ifZeroElseDecrement_zero_normal (h : s r = 0) (run : Executes body s .normal t) :
    Executes (ifZeroElseDecrement r body) s .normal t :=
  then_normal (.leftExit (dec_zero h) rfl) run

theorem ifZeroElseDecrement_zero_halt (h : s r = 0) (run : Executes body s .halt t) :
    Executes (ifZeroElseDecrement r body) s .halt t :=
  then_halt (.leftExit (dec_zero h) rfl) run

theorem whileDecrementing_zero (h : s r = 0) : Executes (whileDecrementing r body) s .normal s :=
  .leftExit (dec_zero h) rfl

theorem whileDecrementing_pos (h : s r ≠ 0)
    (first : Executes body (s.set r (s r - 1)) .normal t) (rest : Executes (whileDecrementing r body) t out after) :
    Executes (whileDecrementing r body) s out after :=
  .reenter (dec_pos h) (.rightExit first (run_continue 1 _) rfl) rest

/-- A list of normal command steps, before choosing the compiler's
binary association of the instructions. -/
inductive LineRuns {V : Type v} [OfNat V 0] [OfNat V 1] [Add V] [Sub V] [DecidableEq V] : List (Program Reg) → (Store V Reg) → (Store V Reg) → Prop where
  | nil {start : (Store V Reg)} : LineRuns [] start start
  | cons {p : (Program Reg)} {ps : List (Program Reg)} {start middle finish : (Store V Reg)} :
    Executes p start .normal middle → LineRuns ps middle finish → LineRuns (p :: ps) start finish

theorem LineRuns.block {ps : List (Program Reg)} (runs : LineRuns ps s t) :
    Executes (Source.block ps) s .normal t := by
  induction runs with
  | nil => exact .instruction _ _
  | @cons p ps s next final first rest ih =>
    cases ps with
    | nil => cases rest; exact first
    | cons q qs => exact then_normal first ih

theorem LineRuns.append {xs ys : List (Program Reg)} (h : LineRuns xs s t) (k : LineRuns ys t after) :
    LineRuns (xs ++ ys) s after := by
  induction h with
  | nil => exact k
  | cons run _ ih => exact .cons run (ih k)

end Source
namespace Source

theorem LineRuns.finish {ps : List (Program Reg)} {s t : (Store V Reg)} (before : LineRuns ps s t)
    {p : (Program Reg)} {out : Flow} {finish : (Store V Reg)} (after : Executes p t out finish)
    (proper : out.fromRight = some out) : Executes (Source.block (ps ++ [p])) s out finish := by
  induction before with
  | nil => exact after
  | @cons head ps start middle last h _ ih =>
    have tail := ih after
    cases shape : ps ++ [p] with
    | nil => simp at shape
    | cons next rest =>
      change Executes (Source.block (head :: (ps ++ [p]))) start out finish
      rw [shape]
      rw [shape] at tail
      exact .rightExit h tail proper

end Source

namespace Source

theorem run_clear (r : Reg) (s : (Store Nat Reg)) : Executes (clear r) s .normal (s.set r 0) := by
  generalize h : s r = n
  induction n generalizing s with
  | zero =>
    change Executes (.seq (dec r) (continue_ 0)) s .normal (s.set r 0)
    have same : s.set r 0 = s := by simpa only [h] using Store.set_same s r
    rw [same]
    exact .leftExit (dec_zero h) rfl
  | succ n ih =>
    change Executes (.seq (dec r) (continue_ 0)) s .normal (s.set r 0)
    have next := ih (s.set r (s r - 1)) (by simp [h])
    rw [Store.set_set] at next
    exact .reenter (dec_pos (by omega)) (run_continue 0 _) next

end Source

end OpenTuring.Compiler
