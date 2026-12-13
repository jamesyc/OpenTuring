module
public import OpenTuring.Store
@[expose] public section

namespace OpenTuring.Compiler

inductive Op (Reg : Type u) where
  | inc (r : Reg)
  | decNZ (r : Reg)
  | break_ (zeros : Nat)
  | continue_ (extraOnes : Nat)
  | halt
  deriving DecidableEq, Repr

inductive Program (Reg : Type u) where
  | op (instruction : Op Reg)
  | seq (left right : Program Reg)
  deriving DecidableEq, Repr

/-- Control at a binary sequence. Break counts left edges and continue
counts right edges. The counts encoded in the table are lexical depths. -/
inductive Flow where
  | normal
  | escape (extraZeros : Nat)
  | repeatAt (extraOnes : Nat)
  | halt
  deriving DecidableEq, Repr

def Op.effect {V : Type v} {Reg : Type u} [DecidableEq Reg] [OfNat V 0] [OfNat V 1] [Add V] [Sub V] [DecidableEq V] :
    Op Reg → Store V Reg → Flow × Store V Reg
  | .inc r, s => (.normal, s.set r (s r + 1))
  | .decNZ r, s =>
    if s r = 0 then (.escape 0, s) else (.normal, s.set r (s r - 1))
  | .break_ 0, s => (.normal, s)
  | .break_ (n + 1), s => (.escape n, s)
  | .continue_ n, s => (.repeatAt n, s)
  | .halt, s => (.halt, s)

/-- A terminal instruction retains the store that witnesses its terminal result. -/
theorem Op.halt_preserves {V : Type v} {Reg : Type u} [DecidableEq Reg]
    [OfNat V 0] [OfNat V 1] [Add V] [Sub V] [DecidableEq V]
    (op : Op Reg) (s : Store V Reg) (stopped : (op.effect s).1 = .halt) :
    (op.effect s).2 = s := by
  cases op with
  | inc r => cases stopped
  | decNZ r =>
    simp only [Op.effect] at stopped ⊢
    split at stopped <;> cases stopped
  | break_ depth => cases depth <;> cases stopped
  | continue_ depth => cases stopped
  | halt => rfl

def Flow.fromLeft : Flow → Option Flow
  | .normal => none
  | .escape 0 => some .normal
  | .escape (n + 1) => some (.escape n)
  | other => some other

def Flow.fromRight : Flow → Option Flow
  | .repeatAt 0 => none
  | .repeatAt (n + 1) => some (.repeatAt n)
  | other => some other

/-- Structured evaluation of the binary register program. The loop rule
only applies after a continue at the owning right edge. -/
inductive Executes {V : Type v} {Reg : Type u} [DecidableEq Reg]
    [OfNat V 0] [OfNat V 1] [Add V] [Sub V] [DecidableEq V] : Program Reg → Store V Reg → Flow → Store V Reg → Prop where
  | instruction (op : Op Reg) (s : Store V Reg) : Executes (.op op) s (op.effect s).1 (op.effect s).2
  | leftExit {flow : Flow} : Executes left s flow t → flow.fromLeft = some out →
      Executes (.seq left right) s out t
  | rightExit {flow : Flow} : Executes left s .normal middle → Executes right middle flow t →
      flow.fromRight = some out → Executes (.seq left right) s out t
  | reenter : Executes left s .normal middle → Executes right middle (.repeatAt 0) next →
      Executes (.seq left right) next out t → Executes (.seq left right) s out t

/-- A structural upper bound on the two kinds of unconsumed jump. -/
def Program.needs {Reg : Type u} : Program Reg → Nat × Nat
  | .op (.decNZ _) => (1, 0)
  | .op (.break_ n) => (n, 0)
  | .op (.continue_ n) => (0, n + 1)
  | .op _ => (0, 0)
  | .seq l r => (max (l.needs.1 - 1) r.needs.1, max l.needs.2 (r.needs.2 - 1))

def Flow.fits (out : Flow) (needs : Nat × Nat) : Prop :=
  match out with
  | .escape n => n + 1 ≤ needs.1
  | .repeatAt n => n + 1 ≤ needs.2
  | _ => True

theorem leftFits {flow out : Flow} {l r : Nat × Nat}
    (h : flow.fits l) (next : flow.fromLeft = some out) :
    out.fits (max (l.1 - 1) r.1, max l.2 (r.2 - 1)) := by
  cases flow with
  | normal => simp [Flow.fromLeft] at next
  | halt => cases next; trivial
  | repeatAt k =>
    cases next
    exact Nat.le_trans h (Nat.le_max_left _ _)
  | escape k =>
    cases k with
    | zero => cases next; trivial
    | succ k =>
      simp only [Flow.fromLeft, Option.some.injEq] at next
      subst out
      simp only [Flow.fits] at h ⊢
      omega

theorem rightFits {flow out : Flow} {l r : Nat × Nat}
    (h : flow.fits r) (next : flow.fromRight = some out) :
    out.fits (max (l.1 - 1) r.1, max l.2 (r.2 - 1)) := by
  cases flow with
  | normal => cases next; trivial
  | halt => cases next; trivial
  | escape k =>
    cases next
    exact Nat.le_trans h (Nat.le_max_right _ _)
  | repeatAt k =>
    cases k with
    | zero => simp [Flow.fromRight] at next
    | succ k =>
      simp only [Flow.fromRight, Option.some.injEq] at next
      subst out
      simp only [Flow.fits] at h ⊢
      omega

theorem Executes.bounded {V : Type v} {Reg : Type u} [DecidableEq Reg]
    [OfNat V 0] [OfNat V 1] [Add V] [Sub V] [DecidableEq V] {p : Program Reg} {s t : Store V Reg} {control : Flow} (h : Executes p s control t) :
    control.fits p.needs := by
  induction h with
  | instruction op s =>
    cases op with
    | inc => trivial
    | decNZ r =>
      by_cases hz : s r = 0 <;> simp [Op.effect, Program.needs, Flow.fits, hz]
    | break_ n => cases n <;> simp [Op.effect, Program.needs, Flow.fits]
    | continue_ n => simp [Op.effect, Program.needs, Flow.fits]
    | halt => trivial
  | leftExit _ next ih => exact leftFits ih next
  | rightExit _ _ next _ ih => exact rightFits ih next
  | reenter _ _ _ _ _ ih => exact ih

def Program.closed {Reg : Type u} (p : Program Reg) : Prop := p.needs = (0, 0)

theorem Program.closed_seq {Reg : Type u} {p q : Program Reg} (hp : p.closed) (hq : q.closed) :
    (Program.seq p q).closed := by
  simp only [Program.closed] at hp hq ⊢
  simp [Program.needs, hp, hq]

theorem Executes.closed_flow {V : Type v} {Reg : Type u} [DecidableEq Reg]
    [OfNat V 0] [OfNat V 1] [Add V] [Sub V] [DecidableEq V] {p : Program Reg} {s t : Store V Reg} {out : Flow}
    (hp : p.closed) (h : Executes p s out t) :
    out = .normal ∨ out = .halt := by
  have fits := h.bounded
  rw [Program.closed] at hp
  rw [hp] at fits
  cases out <;> simp [Flow.fits] at fits ⊢

end OpenTuring.Compiler
