module

public import OpenTuring.RegisterMachine.Renaming

@[expose] public section

namespace OpenTuring.RegisterMachine

variable {R Q L : Type*}

def Instruction.targets : Instruction R Q → List Q
  | .inc _ q | .jmp q => [q]
  | .decNZ _ zero positive => [zero, positive]
  | .halt => []

/-- Every successor of every retained instruction remains in the retained set. -/
def Program.ClosedLabels (p : Program R Q) (live : Q → Prop) : Prop :=
  ∀ q, live q → ∀ dst ∈ (p q).targets, live dst

def Instruction.restrict (op : Instruction R Q) {live : Q → Prop}
    (closed : ∀ q ∈ op.targets, live q) : Instruction R {q // live q} :=
  match op with
  | .inc r dst => .inc r ⟨dst, closed dst (by simp [targets])⟩
  | .decNZ r z p => .decNZ r ⟨z, closed z (by simp [targets])⟩
      ⟨p, closed p (by simp [targets])⟩
  | .jmp dst => .jmp ⟨dst, closed dst (by simp [targets])⟩
  | .halt => .halt

def Program.restrict (p : Program R Q) {live : Q → Prop} (closed : p.ClosedLabels live) :
    Program R {q // live q} :=
  fun q => (p q.val).restrict (closed q.val q.property)

def State.forgetLabel {live : Q → Prop} (s : State R {q // live q}) : State R Q :=
  ⟨s.pc.val, s.regs⟩

private theorem step_restrict_instruction [DecidableEq R] (op : Instruction R Q)
    {live : Q → Prop} (closed : ∀ q ∈ op.targets, live q) (s : State R {q // live q}) :
    (step (fun _ => op.restrict closed) s).map State.forgetLabel =
      step (fun _ => op) s.forgetLabel := by
  cases op with
  | inc | jmp | halt => rfl
  | decNZ r _ _ => cases h : s.regs r <;> simp [step, Instruction.restrict, State.forgetLabel, h]

theorem step_restrict [DecidableEq R] (p : Program R Q) {live : Q → Prop}
    (closed : p.ClosedLabels live) (s : State R {q // live q}) :
    (step (p.restrict closed) s).map State.forgetLabel = step p s.forgetLabel :=
  step_restrict_instruction (p s.pc.val) (closed s.pc.val s.pc.property) s

theorem advance_restrict [DecidableEq R] (p : Program R Q) {live : Q → Prop}
    (closed : p.ClosedLabels live) (s : State R {q // live q}) (n : Nat) :
    (OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step (p.restrict closed)) s n).map State.forgetLabel = OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step p) s.forgetLabel n :=
  OpenTuring.PartialRun.advance_map _ (step_restrict p closed) s n

/-- Drop other rows and renumber the retained labels with the given bijection. -/
def Program.compact (p : Program R Q) {live : Q → Prop}
    (closed : p.ClosedLabels live) (number : {q // live q} ≃ L) : Program R L :=
  (p.restrict closed).rename (Equiv.refl R) number

theorem advance_compact [DecidableEq R] (p : Program R Q) {live : Q → Prop}
    (closed : p.ClosedLabels live) (number : {q // live q} ≃ L)
    (s : State R {q // live q}) (n : Nat) :
    (OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step (p.compact closed number)) (s.rename (Equiv.refl R) number) n).map
      (fun t => (t.rename (Equiv.refl R) number.symm).forgetLabel) = OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step p) s.forgetLabel n := by
  rw [Program.compact, ← advance_rename, Option.map_map, ← advance_restrict p closed]
  congr 1
  funext t
  simp [State.rename, State.forgetLabel]

end OpenTuring.RegisterMachine
