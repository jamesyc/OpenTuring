module
public import I3_276.Compatibility.Statement
public import I3_276.Statement

open OpenTuring.Logic.Membership
@[expose] public section

namespace I3_276.Compatibility

open OpenTuring.Machine

/-- The published tape has the same low-bit-first representation as the library evaluator. -/
def toPacked (c : PalomarI3380.Configuration) : Packed.Configuration :=
  ⟨c.state, c.left, c.right⟩

theorem step_toPacked (c : PalomarI3380.Configuration) :
    (PalomarI3380.step I3_276.machine c).map toPacked = Packed.step Shared.machine (toPacked c) := by
  let row := PalomarI3380.Machine.row I3_276.machine c.state (c.right % 2)
  by_cases stop : 276 ≤ c.state
  · simp [Packed.step, PalomarI3380.step, I3_276.machine, Shared.machine,
      Packed.Machine.ofLiteral, toPacked, stop]
  · by_cases right : row % 2 = 1
    all_goals
      have same : Shared.machine.table.lookup (2 * c.state + c.right % 2) = row := rfl
      unfold Packed.step PalomarI3380.step
      change ((if 276 ≤ c.state then none else if row % 2 = 1 then _ else _).map toPacked) = _
      have limit : Shared.machine.workingStates = 276 := rfl
      simp only [toPacked, same, limit, right, if_true, if_false, stop, Option.map_some]
      rfl

theorem run_toPacked (n : Nat) (c : PalomarI3380.Configuration) :
    (PalomarI3380.run I3_276.machine n c).map toPacked =
      OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step Shared.machine) (toPacked c) n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [PalomarI3380.run, OpenTuring.PartialRun.advance, ← step_toPacked]
    cases h : PalomarI3380.step I3_276.machine c with
    | none => rfl
    | some d => exact ih d

theorem halts_iff :
    PalomarI3380.HaltsFrom I3_276.machine PalomarI3380.blank ↔
      OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Shared.machine) Packed.blank := by
  constructor
  · rintro ⟨n, c, hc, stop⟩
    refine ⟨n, toPacked c, ?_, ?_⟩
    · exact (run_toPacked n PalomarI3380.blank).symm.trans (congrArg (Option.map toPacked) hc)
    · exact (step_toPacked c).symm.trans (congrArg (Option.map toPacked) stop)
  · rintro ⟨n, d, hd, stop⟩
    have m := (run_toPacked n PalomarI3380.blank).trans hd
    cases h : PalomarI3380.run I3_276.machine n PalomarI3380.blank with
    | none => simp [h] at m
    | some c =>
      have eq : toPacked c = d := Option.some.inj ((congrArg (Option.map toPacked) h).symm.trans m)
      subst d
      exact ⟨n, c, h, Option.map_eq_none_iff.mp ((step_toPacked c).trans stop)⟩

private theorem numeral_iff {V : Type} (E : V → V → Prop) (n : Nat) (x : V) :
    PalomarI3380.Logic.Internal.Numeral E n x ↔ OpenTuring.SetTheory.Arithmetic.Numeral E n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [PalomarI3380.Logic.Internal.Numeral, OpenTuring.SetTheory.Arithmetic.Numeral, ih]
    rfl

private theorem literalStep_iff {V : Type} (E : V → V → Prop) (q l r q' l' r' : V) :
    I3_276.Internal.LiteralStep E ⟨q,l,r⟩ ⟨q',l',r'⟩ ↔
      Shared.Internal.LiteralStep E ⟨q,l,r⟩ ⟨q',l',r'⟩ := by
  unfold I3_276.Internal.LiteralStep Shared.Internal.LiteralStep
  rw [show I3_276.literal = Shared.literal from rfl]
  simp only [PalomarI3380.Logic.Internal.Move, OpenTuring.Logic.FirstOrder.Internal.Move,
    PalomarI3380.Logic.Internal.BitCons, OpenTuring.SetTheory.Arithmetic.BitCons, numeral_iff]
  rfl

set_option maxRecDepth 4096 in
/-- Unpacking the three coordinates also transports histories in a possibly nonstandard model. -/
theorem internalHalts_iff {V : Type} (E : V → V → Prop) :
    I3_276.Internal.Halts E ↔ Shared.Internal.Halts E := by
  constructor <;> rintro ⟨n, dom, hist, z, start, finish, hn, hd, hf, hz, hstart, ha, hb,
    ⟨⟨q,l,r⟩, hcode, hq⟩, steps⟩ <;>
    refine ⟨n, dom, hist, z, start, finish, hn, hd, hf, hz, hstart, ha, hb,
      ⟨⟨q,l,r⟩, hcode, hq⟩, ?_⟩ <;>
    intro i hi <;> obtain ⟨j, ⟨qs,ls,rs⟩, ⟨qt,lt,rt⟩, b, a, succ, before, after, hs, ht, transition⟩ := steps i hi <;>
    refine ⟨j, ⟨qs,ls,rs⟩, ⟨qt,lt,rt⟩, b, a, succ, before, after, hs, ht, ?_⟩
  · exact (literalStep_iff E qs ls rs qt lt rt).mp transition
  · exact (literalStep_iff E qs ls rs qt lt rt).mpr transition

end I3_276.Compatibility
