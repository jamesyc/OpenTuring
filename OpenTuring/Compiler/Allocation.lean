module

public import OpenTuring.Compiler.Program
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace OpenTuring.Compiler

universe u v w

variable {R : Type u} {S : Type v} {V : Type w}

def Op.mapRegisters (allocate : R → S) : Op R → Op S
  | .inc r => .inc (allocate r)
  | .decNZ r => .decNZ (allocate r)
  | .break_ n => .break_ n
  | .continue_ n => .continue_ n
  | .halt => .halt

def Program.mapRegisters (allocate : R → S) : Program R → Program S
  | .op ins => .op (ins.mapRegisters allocate)
  | .seq l r => .seq (l.mapRegisters allocate) (r.mapRegisters allocate)

def Op.footprint : Op R → List R
  | .inc r | .decNZ r => [r]
  | _ => []

def Program.footprint : Program R → List R
  | .op ins => ins.footprint
  | .seq l r => l.footprint ++ r.footprint

theorem Op.effect_project [DecidableEq R] [DecidableEq S] [OfNat V 0] [OfNat V 1]
    [Add V] [Sub V] [DecidableEq V] (allocate : R → S) (injective : Function.Injective allocate)
    (op : Op R) (physical : Store V S) :
    (((op.mapRegisters allocate).effect physical).1,
      ((op.mapRegisters allocate).effect physical).2.project allocate) = op.effect (physical.project allocate) := by
  cases op with
  | inc r => exact Prod.ext rfl (Store.set_comp physical allocate (allocate r) r _ (fun _ => injective.eq_iff))
  | decNZ r =>
    by_cases zero : physical (allocate r) = 0
    · simp [Op.mapRegisters, Op.effect, zero, Store.project]
    · simp [Op.mapRegisters, Op.effect, zero, Store.project]
      exact Store.set_comp physical allocate (allocate r) r _ (fun _ => injective.eq_iff)
  | break_ depth => cases depth <;> rfl
  | continue_ => rfl
  | halt => rfl

theorem Op.effect_frame [DecidableEq R] [OfNat V 0] [OfNat V 1] [Add V] [Sub V] [DecidableEq V]
    (op : Op R) (registers : Store V R) {i : R} (outside : i ∉ op.footprint) :
    (op.effect registers).2 i = registers i := by
  cases op with
  | inc r => simpa [Op.effect] using
      (Store.get_set_other registers r i (registers r + 1) (by simpa [Op.footprint] using outside))
  | decNZ r =>
    by_cases zero : registers r = 0 <;> simp [Op.effect, zero, Store.set,
      show i ≠ r by simpa [Op.footprint] using outside]
  | break_ depth => cases depth <;> rfl
  | continue_ => rfl
  | halt => rfl

theorem Executes.frame [OfNat V 0] [OfNat V 1] [Add V] [Sub V] [DecidableEq V] [DecidableEq R] {p : Program R} {s t : Store V R} {out : Flow}
    (execution : Executes p s out t) {i : R} (outside : i ∉ p.footprint) : t i = s i := by
  induction execution with
  | instruction op _ => exact op.effect_frame _ outside
  | leftExit _ _ left => exact left (fun h => outside (List.mem_append_left _ h))
  | rightExit _ _ _ left right =>
    exact (right (fun h => outside (List.mem_append_right _ h))).trans
      (left (fun h => outside (List.mem_append_left _ h)))
  | reenter _ _ _ left right rest =>
    exact (rest outside).trans ((right (fun h => outside (List.mem_append_right _ h))).trans
      (left (fun h => outside (List.mem_append_left _ h))))

theorem Program.footprint_mapRegisters (p : Program R) (allocate : R → S) :
    (p.mapRegisters allocate).footprint = p.footprint.map allocate := by
  induction p with
  | op op => cases op <;> rfl
  | seq l r left right => simp [Program.mapRegisters, Program.footprint, left, right]

/-- Execute the allocated program from any extending register file and preserve its frame. -/
theorem Executes.allocate [OfNat V 0] [OfNat V 1] [Add V] [Sub V] [DecidableEq V] [DecidableEq R] [DecidableEq S] {p : Program R} {s t : Store V R} {out : Flow}
    (execution : Executes p s out t) (allocate : R → S) (injective : Function.Injective allocate)
    (physical : Store V S) (agrees : physical.project allocate = s) :
    ∃ result, Executes (p.mapRegisters allocate) physical out result ∧ result.project allocate = t := by
  induction execution generalizing physical with
  | instruction op s =>
    let effect := (op.mapRegisters allocate).effect physical
    have projected := op.effect_project allocate injective physical
    rw [agrees] at projected
    refine ⟨effect.2, ?_, congrArg Prod.snd projected⟩
    rw [← congrArg Prod.fst projected]
    exact .instruction _ _
  | leftExit _ next left =>
    obtain ⟨result, ran, same⟩ := left physical agrees
    exact ⟨result, .leftExit ran next, same⟩
  | rightExit _ _ next left right =>
    obtain ⟨middle, first, same⟩ := left physical agrees
    obtain ⟨result, last, same⟩ := right middle same
    exact ⟨result, .rightExit first last next, same⟩
  | reenter _ _ _ left right rest =>
    obtain ⟨middle, first, same⟩ := left physical agrees
    obtain ⟨again, next, same⟩ := right middle same
    obtain ⟨result, last, same⟩ := rest again same
    exact ⟨result, .reenter first next last, same⟩

theorem Executes.allocate_frame [OfNat V 0] [OfNat V 1] [Add V] [Sub V] [DecidableEq V] [DecidableEq R] [DecidableEq S] {p : Program R}
    {s t : Store V R} {out : Flow} (execution : Executes p s out t)
    (allocate : R → S) (injective : Function.Injective allocate)
    (physical : Store V S) (agrees : physical.project allocate = s) :
    ∃ result, Executes (p.mapRegisters allocate) physical out result ∧ result.project allocate = t ∧
      ∀ i ∉ p.footprint.map allocate, result i = physical i := by
  obtain ⟨result, ran, same⟩ := execution.allocate allocate injective physical agrees
  exact ⟨result, ran, same, fun i outside => ran.frame (by
    rwa [Program.footprint_mapRegisters])⟩

end OpenTuring.Compiler
