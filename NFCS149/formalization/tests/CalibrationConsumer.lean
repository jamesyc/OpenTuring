module
import NFCS149.Calibration

set_option warningAsError true
assert_not_imported Challenge Solution OpenTuring.Theory.NF.Axioms OpenTuring.Theory.ZF.Axioms

-- This consumer sees the complete native calibration through its public
-- interface and independently of either set-theoretic interpretation.
example : NFCS149.machine.Halts ↔ NFCS149.Calculus.Generated 2 :=
  NFCS149.halts_iff_generated_two

example (halted : NFCS149.machine.Halts) : NFCS149.Calculus.Generated 2 :=
  NFCS149.halts_iff_generated_two.mp halted

example (proof : NFCS149.Calculus.Generated 2) : NFCS149.machine.Halts :=
  NFCS149.halts_iff_generated_two.mpr proof
