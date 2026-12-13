module
public import Berkeley_279.Proof.Arithmetic
public import Berkeley_279.Search.Correctness
public import Berkeley_279.Theory.GraphEquivalence
@[expose] public section

namespace Berkeley_279
open OpenTuring.Machine.Packed

/-- The exact 279-state machine cannot halt if ZF plus a Berkeley cardinal
is consistent, with no additional model-existence assumption. -/
theorem nonhalting_of_consistent (consistent : Theory.Consistent) :
    ¬OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank :=
  Search.blank_nonhalting_iff_consistent.mpr
    (Theory.native_consistent_of_berkeley_consistent consistent)

theorem halting_unprovable_of_arithmetic_soundness (sound : Theory.ArithmeticSigma1Sound) :
    ¬Theory.Provable haltingSentence :=
  halting_unprovable_of_nonhalting sound
    (nonhalting_of_consistent (Theory.consistent_of_arithmetic_soundness sound))

end Berkeley_279
