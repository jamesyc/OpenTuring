module
public import Berkeley_279.Search.Simulation
public import Berkeley_279.Machine.Physical
public import Berkeley_279.Machine.NormalizedProgram
@[expose] public section

namespace Berkeley_279.Search
open OpenTuring OpenTuring.RegisterMachine OpenTuring.Calculus.CGB2

private theorem initial_frame : enumeratorFrame (initialState nativeOperations) = Native.Decoder.logicalStart := by
  unfold enumeratorFrame Native.Decoder.logicalStart
  congr 1
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
  | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

/-- Exact equivalence between the supplied blank-tape machine and its
four-axiom modified proof enumerator, for unrestricted run lengths. -/
theorem blank_halting_iff_enumerator :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Berkeley_279.Machine.machine) OpenTuring.Machine.Packed.blank ↔ OpenTuring.Calculus.CGB2.BeforeAX.EnumeratorHalts Source.extraAxioms := by
  apply Native.Decoder.graph_blank_halting_iff.trans
  apply Native.Decoder.normalized_halting_iff_native.symm.trans
  have result := logicalHalts_iff_enumerator (initialState nativeOperations)
  rw [initial_frame] at result
  exact result

/-- The physical transition table halts exactly when the literal numerical
calculus has a finite refutation. This does not identify that calculus with
ZF plus a Berkeley cardinal. -/
theorem blank_halting_iff_inconsistent :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Berkeley_279.Machine.machine) OpenTuring.Machine.Packed.blank ↔ OpenTuring.Calculus.CGB2.BeforeAX.Inconsistent Source.extraAxioms :=
  blank_halting_iff_enumerator.trans Source.literal_search_iff_inconsistent

theorem blank_nonhalting_iff_consistent :
    (¬ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Berkeley_279.Machine.machine) OpenTuring.Machine.Packed.blank) ↔ OpenTuring.Calculus.CGB2.BeforeAX.Consistent Source.extraAxioms :=
  not_congr blank_halting_iff_inconsistent

end Berkeley_279.Search
