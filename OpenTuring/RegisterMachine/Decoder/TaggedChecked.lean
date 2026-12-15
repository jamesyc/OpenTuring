module
public import OpenTuring.RegisterMachine.Decoder.Tagged

@[expose] public section
namespace OpenTuring.RegisterMachine.Tagged

/-- The tag and two successor slots of a typed instruction. -/
def fields {registers labels : Nat} :
    Instruction (Fin registers) (Fin labels) → Nat × Nat × Nat
  | .inc r q => (r.val, q.val, 0)
  | .decNZ r z q => (registers + r.val, z.val, q.val)
  | .jmp q => (2 * registers, q.val, 0)
  | .halt => (2 * registers + 1, 0, 0)

private theorem decode_fields {registers labels : Nat}
    (i : Instruction (Fin registers) (Fin labels)) :
    instruction? registers labels (fields i).1 (fields i).2.1 (fields i).2.2 = some i := by
  cases i with
  | inc r q => simp [fields, instruction?, r.isLt, q.isLt]
  | decNZ r z q =>
    have h : ¬ registers + r.val < registers := by omega
    simp [fields, instruction?, h, r.isLt, z.isLt, q.isLt]
  | jmp q => simp [fields, instruction?, show ¬2 * registers < registers by omega,
      show ¬2 * registers - registers < registers by omega, q.isLt]
  | halt => simp [fields, instruction?, show ¬2 * registers + 1 < registers by omega,
      show ¬2 * registers + 1 - registers < registers by omega]

/-- Fit a path and typed instruction in one row, or reject without truncation.
The result can be packed into banks or used as a standalone row. -/
def Layout.encode? (l : Layout) {registers labels : Nat}
    (path : Nat) (i : Instruction (Fin registers) (Fin labels)) : Option Nat :=
  let (op, a, b) := fields i
  if path < 2 ^ l.pathBits ∧ op < 2 ^ l.tagBits ∧
      a < 2 ^ l.labelBits ∧ b < 2 ^ l.labelBits then
    some (2 ^ l.pathBits * (2 ^ l.tagBits * (2 ^ l.labelBits * b + a) + op) + path)
  else none

private theorem peel {p x : Nat} (v : Nat) (pos : 0 < p) (h : x < p) :
    (p * v + x) / p = v := by rw [Nat.mul_add_div pos, Nat.div_eq_of_lt h, Nat.add_zero]

theorem Layout.decode_encode? {l : Layout} {registers labels path word : Nat}
    {i : Instruction (Fin registers) (Fin labels)} (ok : l.encode? path i = some word) :
    l.decode registers labels word = some i ∧ word % (2 ^ l.pathBits) = path := by
  cases row : fields i with
  | mk op rest =>
    obtain ⟨a, b⟩ := rest
    simp only [Layout.encode?, row] at ok
    split at ok
    next fits =>
      injection ok with eq
      subst word
      obtain ⟨hp, ht, ha, hb⟩ := fits
      simp only [Layout.decode, Nat.shiftRight_eq_div_pow, Nat.pow_add]
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      rw [peel _ (Nat.two_pow_pos _) hp, peel _ (Nat.two_pow_pos _) ht,
        peel _ (Nat.two_pow_pos _) ha]
      simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hp, and_true]
      simpa only [row] using decode_fields i
    next => contradiction

-- Compare paths through the same accessor used for rows taken from banks.
theorem Layout.path_encode? {l : Layout} {registers labels path word : Nat}
    {i : Instruction (Fin registers) (Fin labels)} (ok : l.encode? path i = some word) :
    l.path word = l.path path := by
  have h := (Layout.decode_encode? ok).2
  unfold Layout.path
  apply List.map_congr_left
  intro j member
  rw [← h, Nat.testBit_mod_two_pow]
  simp [List.mem_range.mp member]

end OpenTuring.RegisterMachine.Tagged
