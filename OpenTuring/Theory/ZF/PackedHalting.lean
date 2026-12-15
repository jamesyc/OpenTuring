module
public import OpenTuring.Theory.ZF.ArithmeticSentences
public import OpenTuring.Arithmetic.PackedHalting

open OpenTuring.Logic.Membership
@[expose] public section
open OpenTuring.Arithmetic.Syntax

namespace OpenTuring.Theory.ZF
open OpenTuring.Logic.FirstOrder
open OpenTuring.Machine.Packed
open OpenTuring.Arithmetic.Machine

/-- The generated set-theoretic halting sentence reads the packed clock in
every ZF model, using that model's own finite histories and natural numbers. -/
theorem packedHalting_reads_clock {format : RowFormat} (machine : Machine format) :
    ReadsOnOmega (UncheckedSetFormula.packedBlankHalting machine) (haltsDef machine).val := by
  refine ⟨UncheckedSetFormula.packedHalting_closed machine 0,?_⟩
  intro V E inhabited model env D
  exact (UncheckedSetFormula.eval_binaryHalting (stateEncoding machine 0) (symbolicTable machine 0)
    (startLabel machine 0) E env).trans (InternalClock.history_iff_arithmetic machine D)

/-- The checked compact sentence reads the very same internal clock,
including in models with nonstandard time. -/
theorem packedHaltingCompact_reads_clock {format : RowFormat} (machine : Machine format) :
    ReadsOnOmega (packedHaltingSentence machine).formula (haltsDef machine).val := by
  refine ⟨UncheckedSetFormula.packedHaltingCompact_closed machine 0, ?_⟩
  intro V E inhabited model env D
  exact (UncheckedSetFormula.eval_binaryHaltingCompact (stateEncoding machine 0)
    (symbolicTable machine 0) (startLabel machine 0) E env).trans
      (InternalClock.history_iff_arithmetic machine D)

theorem packedHalting_sigma1 {format : RowFormat} (machine : Machine format) :
    ∃ p : SigmaFormula, p.bound 0 ∧
      (∀ (V : Type) (E : V → V → Prop) (inhabited : Nonempty V) (model : Model E)
        (s env : Nat → V), (∀ i, OpenTuring.SetTheory.Arithmetic.NatObject E (env i)) →
          (eval E (UncheckedSetFormula.packedBlankHalting machine) s ↔ p.internalEval E env)) ∧
      ∀ env : Nat → Nat, p.value env ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank := by
  obtain ⟨p,scope,rep,meaning⟩ := (packedHalting_reads_clock machine).sigma_representation
    (haltsDef machine).sigma_prop
  exact ⟨p,scope,rep,fun env => (meaning env).trans (eval_blankHalting_iff_halts machine)⟩

end OpenTuring.Theory.ZF
