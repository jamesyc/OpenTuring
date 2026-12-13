module
public import I3_276.Machine.ArithmeticRows
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Simulation
public import OpenTuring.Machine.Step
@[expose] public section

open I3_276.Shared

open OpenTuring

namespace I3_276

open OpenTuring.Machine.Packed

/-- At some time the head sees the indicated low-order word, with arbitrary
higher tape bits. The first bit read has weight one. -/
def ReachesWord (q width word : Nat) : Prop :=
  ∃ n l tail, OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) blank n = some ⟨q, l, width * tail + word⟩

private def UniqueEdge (q bit dst : Nat) : Prop :=
  ∀ (s : Fin 276) (b : Fin 2), machine.table.lookup (2 * s.val + b.val) / 4 = dst →
    s.val = q ∧ b.val = bit ∧ machine.table.lookup (2 * s.val + b.val) % 2 = 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem incoming :
    UniqueEdge 78 0 81 ∧ UniqueEdge 81 0 84 ∧ UniqueEdge 84 0 87 ∧
    UniqueEdge 87 0 92 ∧ UniqueEdge 92 0 99 ∧ UniqueEdge 99 1 107 ∧
    UniqueEdge 107 0 276 := by
  repeat' apply And.intro
  all_goals unfold UniqueEdge
  all_goals decide +kernel

private theorem last_step {n : Nat} {a d : Configuration}
    (h : OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) a (n+1) = some d) :
    ∃ c, OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) a n = some c ∧ step machine c = some d := by
  rw [OpenTuring.PartialRun.advance_append] at h
  cases hrs : OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) a n with
  | none => simp [hrs] at h
  | some c =>
    refine ⟨c, rfl, ?_⟩
    cases hs : step machine c <;> simpa [hrs, OpenTuring.PartialRun.advance, hs] using h

private theorem inspect_right {s t : Configuration} (success : step machine s = some t) :
    ∃ _valid : s.state < 276,
      let row := machine.table.lookup (2 * s.state + s.right % 2)
      row / 4 = t.state ∧ (row % 2 = 1 → s.right / 2 = t.right) := by
  by_cases v : s.state < machine.workingStates
  · refine ⟨v, ?_⟩
    rcases s with ⟨q,l,r⟩
    rw [step_from_row machine q l r v] at success
    dsimp only at success ⊢
    split at success
    · cases success
      exact ⟨rfl, fun _ => rfl⟩
    · rename_i leftMove
      cases success
      exact ⟨rfl, fun h => (leftMove h).elim⟩
  · simp [step, Nat.le_of_not_gt v] at success

private theorem rewind {q bit dst width word : Nat} (nz : dst ≠ 0)
    (edge : UniqueEdge q bit dst) (h : ReachesWord dst width word) :
    ReachesWord q (2*width) (2*word + bit) := by
  obtain ⟨n, l, tail, reach⟩ := h
  cases n with
  | zero =>
    have e := congrArg (Option.map Configuration.state) reach
    simp [OpenTuring.PartialRun.advance, blank] at e
    omega
  | succ n =>
    obtain ⟨s, prefixRun, success⟩ := last_step reach
    obtain ⟨valid, target, dir⟩ := inspect_right success
    obtain ⟨src, read, right⟩ := edge ⟨s.state, valid⟩ ⟨s.right % 2, Nat.mod_lt _ (by decide)⟩ target
    have half := dir right
    dsimp only at src read half
    refine ⟨n, s.left, tail, prefixRun.trans ?_⟩
    apply congrArg some
    cases s with
    | mk state left right =>
      dsimp at src read half ⊢
      congr 1
      rw [Nat.mul_assoc]
      omega

private theorem state_bound {n : Nat} {d : Configuration} (h : OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) blank n = some d) :
    d.state ≤ 276 := by
  cases n with
  | zero =>
    change some blank = some d at h
    cases h
    decide
  | succ n =>
    obtain ⟨s, _, success⟩ := last_step h
    obtain ⟨v, target, _⟩ := inspect_right success
    have bound : ∀ (q : Fin 276) (b : Fin 2), machine.table.lookup (2 * q.val + b.val) / 4 ≤ 276 := by decide +kernel
    exact target ▸ bound ⟨s.state, v⟩ ⟨s.right % 2, Nat.mod_lt _ (by decide)⟩

private theorem advance {q bit dst width word : Nat} (valid : q < 276) (hb : bit < 2)
    (row : machine.table.lookup (2 * q + bit) = 4*dst + 2*bit + 1)
    (h : ReachesWord q (2*width) (2*word + bit)) : ReachesWord dst width word := by
  obtain ⟨n, l, tail, reach⟩ := h
  let r := (2*width)*tail + (2*word + bit)
  have arithmetic : r % 2 = bit ∧ r / 2 = width * tail + word := by
    dsimp [r]
    rw [Nat.mul_assoc]
    omega
  have tick : step machine ⟨q,l,r⟩ = some ⟨dst, 2*l+bit, width*tail+word⟩ := by
    rw [step_from_row machine q l r valid]
    change some (if machine.table.lookup (2 * q + r % 2) % 2 = 1 then _ else _) = _
    rw [arithmetic.1, row]
    have right : (4*dst + 2*bit + 1) % 2 = 1 := by omega
    rw [ite_eq_left right]
    change some (⟨(4 * dst + 2 * bit + 1) / 4,
      2 * l + (4 * dst + 2 * bit + 1) / 2 % 2, r / 2⟩ : Configuration) = _
    rw [arithmetic.2]
    congr 2 <;> omega
  refine ⟨n+1, 2*l+bit, tail, OpenTuring.PartialRun.advance_join reach ?_⟩
  simpa only [OpenTuring.PartialRun.advance_succ, OpenTuring.PartialRun.advance_zero,
    Option.bind_some] using tick

/-- Exact characterization of actual blank-tape halting as reaching the
decoder at state 78 with physical read word 0000010, nearest cell first. -/
theorem halts_iff_reaches_accept_word :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank ↔ ReachesWord 78 128 32 := by
  obtain ⟨e1,e2,e3,e4,e5,e6,e7⟩ := incoming
  constructor
  · rintro ⟨n, c, hit, done⟩
    have low := (step_none_iff machine c).mp done
    change 276 ≤ c.state at low
    have eq := Nat.le_antisymm (state_bound hit) low
    have last : ReachesWord 276 1 0 := by
      rcases c with ⟨q,l,r⟩
      change q = 276 at eq
      subst q
      exact ⟨n,l,r,by simpa using hit⟩
    exact rewind (by decide) e1 (rewind (by decide) e2 (rewind (by decide) e3
      (rewind (by decide) e4 (rewind (by decide) e5 (rewind (by decide) e6
      (rewind (by decide) e7 last))))))
  · intro h
    have h1 : ReachesWord 81 64 16 := advance (q := 78) (bit := 0) (by decide) (by decide) (by decide +kernel) h
    have h2 : ReachesWord 84 32 8 := advance (q := 81) (bit := 0) (by decide) (by decide) (by decide +kernel) h1
    have h3 : ReachesWord 87 16 4 := advance (q := 84) (bit := 0) (by decide) (by decide) (by decide +kernel) h2
    have h4 : ReachesWord 92 8 2 := advance (q := 87) (bit := 0) (by decide) (by decide) (by decide +kernel) h3
    have h5 : ReachesWord 99 4 1 := advance (q := 92) (bit := 0) (by decide) (by decide) (by decide +kernel) h4
    have h6 : ReachesWord 107 2 0 := advance (q := 99) (bit := 1) (by decide) (by decide) (by decide +kernel) h5
    obtain ⟨n,l,r,hit⟩ := advance (q := 107) (bit := 0) (dst := 276) (width := 1) (word := 0)
      (by decide) (by decide) (by decide +kernel) h6
    exact ⟨n, _, hit, (step_none_iff ..).mpr (Nat.le_refl 276)⟩

end I3_276
