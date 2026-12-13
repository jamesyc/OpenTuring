module
public import Berkeley_279.Statement
public import OpenTuring.Theory.ZF.PackedHalting

open OpenTuring.Logic.Membership
@[expose] public section
open OpenTuring.Arithmetic.Syntax

namespace Berkeley_279
open OpenTuring.Logic.FirstOrder
open OpenTuring.Machine.Packed

theorem haltingSentence_reads_clock : OpenTuring.Theory.ZF.ReadsOnOmega haltingSentence
    (OpenTuring.Arithmetic.Machine.haltsDef Machine.machine).val :=
  OpenTuring.Theory.ZF.packedHalting_reads_clock Machine.machine

/-- Representation of the exact public sentence in every model of the
stated Berkeley theory, not merely the standard set universe. -/
theorem halting_is_sigma1 :
    ∃ p : SigmaFormula, p.bound 0 ∧ Theory.RepresentsArithmetic p haltingSentence ∧
      ∀ env : Nat → Nat, p.value env ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank := by
  obtain ⟨p,scope,rep,meaning⟩ := OpenTuring.Theory.ZF.packedHalting_sigma1 Machine.machine
  exact ⟨p,scope,⟨haltingSentence_closed,fun V E inhabited model =>
    rep V E inhabited (Theory.model_is_ZF model)⟩,meaning⟩

theorem halting_unprovable_of_nonhalting (sound : Theory.ArithmeticSigma1Sound)
    (nonhalting : ¬OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank) : ¬Theory.Provable haltingSentence := by
  obtain ⟨p,scope,rep,meaning⟩ := halting_is_sigma1
  exact fun proof => nonhalting ((meaning _).mp (sound p scope haltingSentence rep proof (fun _ => 0)))

end Berkeley_279
