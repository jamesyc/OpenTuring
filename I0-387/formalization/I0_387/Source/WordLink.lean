module
public import I0_387.MacroBounds
public import I0_387.Source.StackRun
public import I0_387.SourceControl

@[expose] public section

/-! Relocation of a local operator trace to the shared source interpreter. -/
namespace I0_387.Source.CounterMacros
open OpenTuring.RegisterMachine.Observable SourceControl

def located (i next pc : Nat) : Nat :=
  if pc = MacroProgram.exit then next else base+64*i+pc

theorem template_at {i} (hi : i < 511) (hc : (SourceData.newChar i).toNat < 128) :
    template i = MacroProgram.compile (SourceData.newChar i) := by
  simp [template,hi,SourceControl.templates_exact,guard,hc]

end I0_387.Source.CounterMacros
