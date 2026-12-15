module
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Simulation
@[expose] public section

namespace OpenTuring.Machine.Packed

/-- Reflect the tape about the scanned square, without changing its symbol. -/
def reflectConfiguration (c : Configuration) : Configuration :=
  ⟨c.state, c.right / 2, 2 * c.left + c.right % 2⟩

theorem reflect_involution (c : Configuration) :
    reflectConfiguration (reflectConfiguration c) = c := by
  rcases c with ⟨q, l, r⟩
  simp only [reflectConfiguration, Configuration.mk.injEq, true_and]
  omega

/-- The target and written bit agree and the move direction is reversed. -/
def MirroredRow (original reflected : Nat) : Prop :=
  reflected / 4 = original / 4 ∧ reflected / 2 % 2 = original / 2 % 2 ∧
    reflected % 2 = 1 - original % 2
  deriving Decidable

variable {f g : RowFormat} {source : Machine f} {target : Machine g}

structure Mirrors (source : Machine f) (target : Machine g) : Prop where
  states : target.workingStates = source.workingStates
  rows : ∀ (q : Fin source.workingStates) (b : Fin 2),
    MirroredRow (source.table.lookup (2 * q.val + b.val)) (target.table.lookup (2 * q.val + b.val))

/-- One low bit per row, independent of the target state width. -/
def RowFormat.directionMask (format : RowFormat) (rows : Nat) : Table format :=
  format.pack (List.replicate rows ⟨1, Nat.one_lt_two_pow (by simp [RowFormat.width])⟩)

private theorem mirrored_xor_one (x : Nat) : MirroredRow x (x ^^^ 1) := by
  have high : (x ^^^ 1) / 2 = x / 2 := by
    change (x ^^^ 1) >>> 1 = x >>> 1
    rw [Nat.shiftRight_xor_distrib, show (1 : Nat) >>> 1 = 0 from rfl, Nat.xor_zero]
  have low := @Nat.xor_mod_two_eq_one x 1
  unfold MirroredRow
  omega

/-- A single packed equality certifies reflection on all live states. -/
theorem Mirrors.of_directionMask {m n : Machine f} (states : n.workingStates = m.workingStates)
    (mask : n.table.bits = m.table.bits ^^^ (f.directionMask (2*m.workingStates)).bits) :
    Mirrors m n := by
  refine ⟨states, fun q b => ?_⟩
  let i := 2*q.val + b.val
  have h : (f.directionMask (2*m.workingStates)).lookup i = 1 := by
    unfold RowFormat.directionMask
    rw [RowFormat.lookup_pack _ _ _ (by rw [List.length_replicate]; dsimp [i]; omega)]
    simp
  have row : n.table.lookup i = m.table.lookup i ^^^ 1 := by
    rw [← h]
    simp only [Table.lookup, mask, Nat.shiftRight_xor_distrib, RowFormat.radix, Nat.xor_mod_two_pow]
  exact row.symm ▸ mirrored_xor_one (m.table.lookup i)

/-- Direction reflection commutes with a literal step for every tape. -/
theorem Mirrors.step_map (h : Mirrors source target) (c : Configuration) :
    (step source c).map reflectConfiguration =
      step target (reflectConfiguration c) := by
  rcases c with ⟨q, l, r⟩
  by_cases live : q < source.workingStates
  · have active : ¬source.workingStates ≤ q := Nat.not_le_of_lt live
    have row := h.rows ⟨q, live⟩ ⟨r % 2, Nat.mod_lt _ (by decide)⟩
    dsimp only [MirroredRow] at row
    have read : (2 * l + r % 2) % 2 = r % 2 := by omega
    have tail : (2 * l + r % 2) / 2 = l := by omega
    simp only [step, reflectConfiguration, h.states, active, ↓reduceIte, read, tail, row.1, row.2.1, row.2.2]
    rcases Nat.mod_two_eq_zero_or_one (source.table.lookup (2 * q + r % 2)) with d | d
    · simp only [d, show ¬0 = 1 from by decide, show 1 - 0 = 1 from rfl,
        ↓reduceIte, Option.map_some, reflectConfiguration]
      congr 2 <;> omega
    · simp only [d, show 1 - 1 = 0 from rfl, show ¬0 = 1 from by decide,
        ↓reduceIte, Option.map_some, reflectConfiguration]
      congr 2 <;> omega
  · have stopped : source.workingStates ≤ q := Nat.le_of_not_gt live
    simp only [step, reflectConfiguration, h.states, stopped, ↓reduceIte, Option.map_none]

theorem Mirrors.run_map (h : Mirrors source target) (c : Configuration) (n : Nat) :
    (OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step source) c n).map reflectConfiguration =
      OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step target) (reflectConfiguration c) n :=
  OpenTuring.PartialRun.advance_map reflectConfiguration h.step_map c n

theorem Mirrors.halts_iff (h : Mirrors source target) (c : Configuration) :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step source) c ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step target) (reflectConfiguration c) :=
  OpenTuring.PartialRun.halts_map_iff reflectConfiguration h.step_map c

end OpenTuring.Machine.Packed
