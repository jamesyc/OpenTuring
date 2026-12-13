module
public import I3_276.Search.Compile
public import I3_276.Search.Semantics
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Simulation

open OpenTuring (Store)

open OpenTuring.Machine.Simulation (Terminates)
@[expose] public section

open OpenTuring

namespace I3_276.Search


def labelPC : Label → Nat | .entry => 0 | .context => 11034 | .rows => 2

/-- A structured statement's entry point and normal continuation in the
flat source program. Labels leave their enclosing statements. -/
inductive Layout (c : Code) : Stmt → Nat → Nat → Prop
  | inc : r < 12 → c.row i = some (.inc r k) → Layout c (.inc r) i k
  | nil : Layout c (.seq []) k k
  | cons : Layout c p i j → Layout c (.seq ps) j k → Layout c (.seq (p::ps)) i k
  | branch : r < 12 → c.row i = some (.decNZ r b a) →
      Layout c p a k → Layout c q b k → Layout c (.branch r p q) i k
  | loop : r < 12 → c.row i = some (.decNZ r k a) → Layout c b a i →
      Layout c (.loop r post b) (if post then a else i) k
  | go : Layout c (.go l) (labelPC l) k
  | halt : c.row i = some .halt → Layout c .halt i k

def stateOf (i : Nat) (s : (Store Nat (Fin 12))) : State :=
  ⟨i, fun r => if r < 12 then s (reg r) else 0⟩

private theorem state_write (i k r v : Nat) (s : (Store Nat (Fin 12))) (valid : r < 12) :
    (stateOf i s).write k r v = stateOf k (s.set (reg r) v) := by
  unfold stateOf State.write OpenTuring.Store.set
  congr 1
  funext t
  by_cases same : t = r
  · subst t
    simp [Store.set, valid]
  by_cases small : t < 12
  · have diff : reg t ≠ reg r := by
      intro e
      have := congrArg Fin.val e
      simp [reg,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt valid] at this
      exact same this
    simp [small,same,Store.set,diff]
  · simp [small,same]

inductive Path (c : Code) : State → State → Prop
  | refl (s) : Path c s s
  | cons : sourceStep c s = some t → Path c t last → Path c s last

theorem Path.trans {c s t u} (a : Path c s t) (b : Path c t u) : Path c s u := by
  induction a with
  | refl => exact b
  | cons h _ ih => exact .cons h (ih b)

theorem Path.terminates {c s t} (a : Path c s t) (h : Terminates (sourceStep c) t) :
    Terminates (sourceStep c) s := by
  induction a with
  | refl => exact h
  | cons e _ ih => exact .advance e (ih h)

def Result (c : Code) (origin : State) (k : Nat) (out : Flow) (t : (Store Nat (Fin 12))) : Prop :=
  match out with
  | .normal => Path c origin (stateOf k t)
  | .go l => Path c origin (stateOf (labelPC l) t)
  | .halt => Terminates (sourceStep c) origin

private theorem Result.before {c s t k out u} (path : Path c s t) (r : Result c t k out u) :
    Result c s k out u := by
  cases out with
  | normal | go => exact path.trans r
  | halt => exact path.terminates r

private theorem Result.exit {c s j k out u} (ex : out ≠ .normal) (r : Result c s j out u) :
    Result c s k out u := by cases out <;> simp_all [Result]

private theorem dec_pos {c : Code} {i r a b s} (h : c.row i = some (.decNZ r b a)) (hr : r < 12)
    (notZero : s (reg r) ≠ 0) : sourceStep c (stateOf i s) = some (stateOf a (debit s r)) := by
  simp [sourceStep_eq, stateOf, h, hr,notZero]
  exact state_write i a r _ _ hr

private theorem dec_zero {c : Code} {i r a b s} (h : c.row i = some (.decNZ r b a)) (hr : r < 12)
    (zero : s (reg r) = 0) : sourceStep c (stateOf i s) = some (stateOf b s) := by
  simp [stateOf,sourceStep_eq,h,hr,zero]

/-- Structural refinement, including repeated loop iterations and exits
from the middle of a nested block. -/
theorem runs_refine {p s out t} (h : Runs p s out t) {c : Code} {i k} (placed : Layout c p i k) :
    Result c (stateOf i s) k out t := by
  induction h generalizing i k with
  | inc s r =>
    cases placed with
    | inc hr row =>
      apply Path.cons (t := stateOf _ _ ) _ (.refl _)
      simp [sourceStep_eq, stateOf, row, hr]
      exact state_write _ _ _ _ _ hr
  | nil => cases placed; exact .refl _
  | cons _ _ hp hs =>
    cases placed with
    | cons pre tail => exact Result.before (hp pre) (hs tail)
  | consExit ex _ hp =>
    cases placed with
    | cons pre _ => exact Result.exit ex (hp pre)
  | pos nz _ ih =>
    cases placed with
    | branch hr row yes _ => exact Result.before (.cons (dec_pos row hr nz) (.refl _)) (ih yes)
  | zero z _ ih =>
    cases placed with
    | branch hr row _ no => exact Result.before (.cons (dec_zero row hr z) (.refl _)) (ih no)
  | loopZero b z =>
    cases placed with
    | loop hr row body => exact Path.cons (dec_zero row hr z) (.refl _)
  | loopPos nz _ _ ib il =>
    cases placed with
    | loop hr row body =>
      exact Result.before (.cons (dec_pos row hr nz) (ib body)) (il (.loop hr row body))
  | loopExit nz ex _ ib =>
    cases placed with
    | loop hr row body =>
      exact Result.before (.cons (dec_pos row hr nz) (.refl _)) (Result.exit ex (ib body))
  | post _ _ ib il =>
    cases placed with
    | loop hr row body => exact Result.before (ib body) (il (.loop hr row body))
  | postExit ex _ ih =>
    cases placed with
    | loop _ _ body => exact Result.exit ex (ih body)
  | go => cases placed; exact Path.refl _
  | halt =>
    cases placed with
    | halt row => exact .stop (by simp [sourceStep_eq, stateOf,row])

end I3_276.Search
