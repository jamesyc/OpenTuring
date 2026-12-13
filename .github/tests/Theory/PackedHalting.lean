module
import OpenTuring.Theory.ZF.PackedHalting

open OpenTuring.Machine.Packed OpenTuring.Arithmetic.Syntax

example (m : Machine ⟨10⟩) :
    ∃ p : SigmaFormula, p.bound 0 ∧
      ∀ env : Nat → Nat, p.value env ↔ OpenTuring.PartialRun.Halts (step m) blank := by
  obtain ⟨p, closed, _, reads⟩ := OpenTuring.Theory.ZF.packedHalting_sigma1 m
  exact ⟨p, closed, reads⟩
