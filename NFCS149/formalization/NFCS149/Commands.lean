module
public import NFCS149.Calculus
public import OpenTuring.Search.ProofCommands

/-! Source command semantics and proof-word completeness for the seven rows.

This uses the NF132 header/sweep/promotion argument with the target's seven
rows. The command model is independently defined here. Its equivalence to
the literal 149-state tape, its startup and its exhaustive cursor scheduler
are separate obligations, not hypotheses hidden in the results below.
-/
@[expose] public section

namespace NFCS149.Commands

open NFCS149.Calculus
open OpenTuring.Calculus.BinaryImplication
open OpenTuring.Calculus.Detachment
open OpenTuring.Search.ProofCommands

def retainedRows (rank : Nat) : List Row :=
  if rank = 0 then
    [.konst, .tester, .extensional, .congruence, .composition, .transitivity]
  else rowOrder

/-- Newest values first; the seventh row is omitted only at rank zero. -/
def kept (a b c : Nat) : List Nat :=
  (retainedRows a).reverse.map (fun row => value row a b c)

def rows : Rows where
  values := kept
  zeroWidth := 6
  zero_length := by intro b c; rfl

theorem retained_iff (row : Row) (rank : Nat) :
    row ∈ retainedRows rank ↔ (row = .cantorian → 0 < rank) := by
  by_cases h : rank = 0
  · subst rank
    cases row <;> simp [retainedRows]
  · have hp : 0 < rank := Nat.pos_of_ne_zero h
    cases row <;> simp [retainedRows, rowOrder, h, hp]

theorem row_mem_kept (row : Row) (a b c : Nat) (guard : Admissible row a c) :
    value row a b c ∈ kept a b c := by
  apply List.mem_map.mpr
  exact ⟨row, List.mem_reverse.mpr ((retained_iff row a).mpr guard.2), rfl⟩

theorem basis_of_mem_kept {a b c n : Nat} (hc : 0 < c) (member : n ∈ kept a b c) : Basis n := by
  obtain ⟨row, hr, eq⟩ := List.mem_map.mp member
  have hr' := (retained_iff row a).mp (List.mem_reverse.mp hr)
  rw [← eq]
  exact .row row a b c ⟨hc, hr'⟩

theorem basis_iff (n : Nat) : rows.Basis n ↔ Basis n := by
  constructor
  · rintro (rfl | ⟨a, b, c, hc, member⟩)
    · exact .zero
    · exact basis_of_mem_kept hc member
  · intro h
    cases h with
    | zero => exact Or.inl rfl
    | row row a b c guard => exact Or.inr ⟨a, b, c, guard.1, row_mem_kept row a b c guard⟩

theorem derivation_iff (n : Nat) : rows.Derives E n ↔ Generated n :=
  ⟨fun h => h.mono (fun b => (basis_iff _).mp b),
   fun h => h.mono (fun b => (basis_iff _).mpr b)⟩

abbrev sourceRun := run rows E
abbrev SourceHit := Hit rows E 2
abbrev SourceGood := Good Safe

private theorem implication_nonzero (a b : Nat) : E a b ≠ 0 :=
  Nat.ne_of_gt (imp_pos a b)

/-- Every numerical derivation has a finite program which produces its value
above arbitrary incoming registers and an arbitrary saved stack. -/
theorem source_compile {n : Nat} (proof : Generated n) : Builds rows E n :=
  compile rows E imp_eq implication_nonzero ((derivation_iff n).mpr proof)

theorem kept_safe (a b c : Nat) (hc : 0 < c) (n : Nat) (h : n ∈ rows.values a b c) : Safe n :=
  .proof (.base (basis_of_mem_kept hc h))

theorem source_preserves {s : State} (good : SourceGood s) (word : Word) :
    SourceGood (sourceRun s word) :=
  good_run rows E (.proof generated_zero) (fun h => .header h)
    (fun h p => safe_mp h p) kept_safe good word

theorem source_hit_sound {s : State} (good : SourceGood s) {word : Word}
    (hit : SourceHit s word) : Generated 2 := by
  have safe : Safe 2 := hit_sound rows E (.proof generated_zero) (fun h => .header h)
    (fun h p => safe_mp h p) kept_safe good hit
  exact safe_two_iff.mp safe

/-- A finite source command word detects precisely a numerical derivation of
the alarm value. The left-to-right direction supplies a word for every input
state, including states whose initial data are not themselves safe. -/
theorem source_detection_iff :
    Generated 2 ↔ ∃ word : Word, ∀ s : State, SourceHit s word := by
  constructor
  · intro proof
    exact compiled_detects rows E imp_eq implication_nonzero ((derivation_iff 2).mpr proof)
  · rintro ⟨word, detects⟩
    have safe : SourceGood ⟨0, [], 0, 0⟩ :=
      ⟨.proof generated_zero, .proof generated_zero, by simp⟩
    exact source_hit_sound safe (detects _)

theorem kept_length (a b c : Nat) : (kept a b c).length = if a = 0 then 6 else 7 := by
  by_cases h : a = 0 <;> simp [kept, retainedRows, rowOrder, h]

theorem generated_list_length (cache parameter rank : Nat) :
    (rows.generate cache parameter rank).length = 7 * rank + 6 := by
  induction rank generalizing cache with
  | zero => rfl
  | succ rank ih =>
    rw [Rows.generate, List.length_append, ih]
    change 7 * rank + 6 + (kept (rank + 1) parameter (cache + 1)).length = _
    rw [kept_length, ite_eq_right (Nat.succ_ne_zero _)]
    omega

/-- An emit command creates seven additional ordinary entries per block. -/
theorem emit_stack_length (s : State) (immediate rank : Nat) :
    (step rows E s (.emit immediate rank)).stack.length = 7 * rank + 7 + s.stack.length := by
  simp only [step, feed, List.length_tail, List.length_append, generated_list_length, List.length_cons]
  omega

end NFCS149.Commands
