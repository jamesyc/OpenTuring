module
import NFCS149.ModelCommand
import NFCS149.ModelPhysicalStartup
import NFCS149.ModelCalibration
import NFCS149.ModelSourceSafety
import NFCS149.ModelCompiler.Proofs
import NFCS149.ModelCompleteness

set_option warningAsError true
assert_not_imported Challenge Solution OpenTuring.Theory.NF.Axioms OpenTuring.Theory.ZF.Axioms

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine
open OpenTuring.RegisterMachine.ModelMacros
open NFCS149.RegisterProgram NFCS149.ModelRegisterMacros
open NFCS149.RegisterMacros (label)

-- The source rank and all register contents range over the complete PA model.
example {A : Type} [L_arith.Structure A] (model : A ⊨ PA)
    (rank cache top parameter stack word : A) :
    ∃ output, NFCS149.ModelRows.Generated parameter rank cache top stack output ∧
      Continuation program
        ⟨label 30000, bank (zeroA A) top rank parameter cache (zeroA A) stack word⟩
        ⟨label 1909, bank (zeroA A)
          (NFCS149.ModelPostfix.value .cantorian (zeroA A) parameter (addA A cache rank))
          (zeroA A) parameter (addA A cache rank) (zeroA A) output word⟩ :=
  NFCS149.ModelRows.batch_loop model rank cache top parameter stack word

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA)
    (top parameter stack immediate word : A) :
    ArithRMHalts A program
      ⟨label 8, bank (zeroA A) top (zeroA A) parameter (ofNatA A 2) (zeroA A) stack
        (pairC A (zeroA A) (pairC A immediate word))⟩ :=
  NFCS149.ModelCommand.pop_halts model top parameter stack immediate word

-- The two histories in this equivalence are internal to the same PA model.
example {A : Type} [L_arith.Structure A] (model : A ⊨ PA) :
    (A ⊨ OpenTuring.Arithmetic.Model.BinaryHistory.sigma1Halts NFCS149.machine) ↔
      ArithRMHalts A program
        (ArithRMState.ofNat A ⟨label 8, NFCS149.PhysicalStartup.epochStore⟩) :=
  NFCS149.ModelPhysicalStartup.internal_halts_iff_epoch model

-- Source iteration, including every refill, has internal rather than external length.
example {A : Type} [L_arith.Structure A] (model : A ⊨ PA) :
    (A ⊨ OpenTuring.Arithmetic.Model.BinaryHistory.sigma1Halts NFCS149.machine) ↔
      IterationHalts (NFCS149.ModelSource.next model) NFCS149.ModelSource.alarm
        (NFCS149.initialSource (A := A)) :=
  NFCS149.internal_halts_iff_source model

-- This target is a genuine beta-coded derivation, defined independently of execution.
example {A : Type} [L_arith.Structure A] (model : A ⊨ PA)
    (halting : A ⊨ OpenTuring.Arithmetic.Model.BinaryHistory.sigma1Halts NFCS149.machine) :
    NFCS149.ModelProofs.Generated (ofNatA A 2) :=
  NFCS149.internal_generated_two_of_halting model halting

-- A proof book, with unrestricted internal length, compiles before the
-- incoming data are chosen. Epoch scheduling is a separate theorem.
example {A : Type} [L_arith.Structure A] (model : A ⊨ PA)
    (proof : NFCS149.ModelProofs.Generated (ofNatA A 2)) :
    ∃ word, ∀ top parameter cache stack, stack ≠ zeroA A →
      NFCS149.ModelCompiler.Halts model
        (NFCS149.ModelCompiler.ready top parameter cache stack word) :=
  NFCS149.ModelCompiler.halting_word model proof

-- The actual residual scheduler finds every internally compiled proof word.
example {A : Type} [L_arith.Structure A] (model : A ⊨ PA) :
    (A ⊨ OpenTuring.Arithmetic.Model.BinaryHistory.sigma1Halts NFCS149.machine) ↔
      NFCS149.ModelProofs.Generated (ofNatA A 2) :=
  NFCS149.internal_halts_iff_generated_two model
