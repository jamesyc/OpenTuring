module
public import Berkeley_279.Machine.GraphHalting
public import OpenTuring.RegisterMachine.NumericEmbedding
@[expose] public section

namespace Berkeley_279.Native.Decoder

open OpenTuring.RegisterMachine

def logicalRegister (r : Fin 9) : Fin 9 :=
  match r with
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨7, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨8, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨6, _⟩ => ⟨0, by decide⟩
  | ⟨7, _⟩ => ⟨5, by decide⟩
  | ⟨8, _⟩ => ⟨6, by decide⟩

def registerEquiv : Fin 9 ≃ Fin 9 where
  toFun := physicalRegister
  invFun := logicalRegister
  left_inv := by
    change ∀ r : Fin 9, logicalRegister (physicalRegister r) = r
    decide +kernel
  right_inv := by
    change ∀ r : Fin 9, physicalRegister (logicalRegister r) = r
    decide +kernel

abbrev logicalProgram := graph.programWithFallback id (fun _ => .halt)
abbrev physicalProgram := graph.programWithFallback physicalRegister (fun _ => .halt)

theorem rename_logical_program :
    logicalProgram.rename registerEquiv (Equiv.refl (Fin graph.size)) = physicalProgram := by
  funext pc
  change (graph.programWithFallback id (fun _ => .halt) pc).map physicalRegister id = graph.programWithFallback physicalRegister (fun _ => .halt) pc
  exact (graph.program_map physicalRegister (fun _ => .halt) pc).symm

/-- The source can retain clear-loop jumps even where the physical decoder
inlines a decrement. Only the marked native sites apply that bypass. -/
theorem selective_bypass : Bypasses physicalProgram finiteCommand := by
  intro pc
  unfold finiteCommand
  split
  · exact graph.inline_bypasses physicalRegister (fun _ => .halt) (by intros pc target impossible; cases impossible) pc
  · exact Or.inl rfl

open OpenTuring.RegisterMachine.NumericEmbedding

def logicalStart : OpenTuring.RegisterMachine.State (Fin 9) (Fin graph.size) :=
  ⟨⟨21, by decide⟩, fun r => if r.val = 0 then 2 else 0⟩

def physicalStart : OpenTuring.RegisterMachine.State (Fin 9) (Fin graph.size) :=
  ⟨⟨21, by decide⟩, fun r => if r.val = 6 then 2 else 0⟩

theorem rename_start :
    logicalStart.rename registerEquiv (Equiv.refl (Fin graph.size)) = physicalStart := by
  change (⟨⟨21, by decide⟩, _⟩ : OpenTuring.RegisterMachine.State (Fin 9) (Fin graph.size)) = _
  congr 1
  funext r
  revert r
  decide +kernel

theorem embed_start : embedState physicalStart = start := by
  change (⟨21, extendRegisters (fun r : Fin 9 => if r.val = 6 then 2 else 0)⟩ : State) = _
  congr 1
  funext r
  by_cases h : r < 9
  · simp [extendRegisters, h]
  · have different : r ≠ 6 := by omega
    simp [extendRegisters, h, different]

/-- Logical source halting, selective clear-loop bypass, numerical-register
embedding, and the native termination predicate have exactly the same scope. -/
theorem logical_halting_iff_native :
    OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step logicalProgram) logicalStart ↔
      OpenTuring.Machine.Simulation.Terminates step start := by
  have rename := OpenTuring.PartialRun.halts_map_iff
    (fun s => s.rename registerEquiv (Equiv.refl (Fin graph.size)))
    (step_rename logicalProgram registerEquiv (Equiv.refl (Fin graph.size))) logicalStart
  change OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step logicalProgram) logicalStart ↔
    OpenTuring.PartialRun.Halts
      (OpenTuring.RegisterMachine.step (logicalProgram.rename registerEquiv (Equiv.refl (Fin graph.size))))
      (logicalStart.rename registerEquiv (Equiv.refl (Fin graph.size))) at rename
  rw [rename_logical_program, rename_start] at rename
  refine rename.trans ((halts_bypass_iff physicalProgram finiteCommand selective_bypass physicalStart).trans ?_)
  have embed := embed_halting_iff (source := finiteCommand) (target := program)
    (fun q => by simp only [program, cmd, q.isLt, ↓reduceDIte]) physicalStart
  rw [embed_start] at embed
  exact embed.trans (OpenTuring.Machine.Simulation.Terminates.iff_halts _ _).symm

end Berkeley_279.Native.Decoder
