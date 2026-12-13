module
import OpenTuring.RegisterMachine.Compression
import OpenTuring.RegisterMachine.Restriction
import OpenTuring.Machine.Reach
meta import OpenTuring.RegisterMachine.Basic
meta import OpenTuring.RegisterMachine.Compression

namespace RegisterCompression

open OpenTuring.RegisterMachine

inductive Label where
  | entry | middle | update | stop | dead
  deriving DecidableEq

def original : Program (Fin 1) Label
  | .entry => .jmp .middle
  | .middle => .jmp .update
  | .update => .inc 0 .stop
  | .stop => .halt
  | .dead => .jmp .dead

#guard compressJumps original 2 .entry == .inc 0 .stop
#guard compressJumps original 20 .dead == .jmp .dead
#guard compressJumps original 1 .entry == original .entry

example (s : State (Fin 1) Label) : OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (compressJumps original 2)) s ↔ OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step original) s :=
  halts_compressJumps_iff original 2 s

example (regs : Fin 1 → Nat) : ¬ OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step (compressJumps original 20)) ⟨.dead, regs⟩ := by
  intro halted
  apply not_halts_on_jump_region original (· = .dead) _ ⟨.dead, regs⟩ rfl
    ((halts_compressJumps_iff original 20 _).mp halted)
  rintro _ rfl
  exact ⟨.dead, rfl, rfl⟩

def retained (q : Label) : Prop := q ≠ .dead

theorem closed : original.ClosedLabels retained := by
  intro q live dst edge
  cases q <;> simp [retained, original, Instruction.targets] at live edge ⊢ <;> simp [edge]

abbrev Live := {q // retained q}

def reorder : Live ≃ Live where
  toFun q := match q with
    | ⟨.entry, _⟩ => ⟨.stop, by unfold retained; decide⟩
    | ⟨.stop, _⟩ => ⟨.entry, by unfold retained; decide⟩
    | other => other
  invFun q := match q with
    | ⟨.entry, _⟩ => ⟨.stop, by unfold retained; decide⟩
    | ⟨.stop, _⟩ => ⟨.entry, by unfold retained; decide⟩
    | other => other
  left_inv := by rintro ⟨q, h⟩; cases q <;> rfl
  right_inv := by rintro ⟨q, h⟩; cases q <;> rfl

example (s : State (Fin 1) Live) (n : Nat) :
    (OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step (original.compact closed reorder)) (s.rename (Equiv.refl _) reorder) n).map
      (fun t => (t.rename (Equiv.refl _) reorder.symm).forgetLabel) = OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step original) s.forgetLabel n :=
  advance_compact original closed reorder s n

example (regs : Fin 1 → Nat) :
    OpenTuring.PartialRun.Positive (step original) ⟨.entry, regs⟩ ⟨.update, regs⟩ :=
  OpenTuring.PartialRun.Positive.iff_advance.mpr ⟨2, by decide, rfl⟩

end RegisterCompression
