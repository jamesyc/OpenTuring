module
public import Std
@[expose] public section

namespace OpenTuring.Compiler.Source

/-- Saturating dispatch. A selector above the final index arrives at
the final branch with a nonzero residual in the selector register. -/
def selectBranch {α : Type} : List α → Nat → Option (α × Nat)
  | [], _ => none
  | [p], n => some (p, n)
  | p :: _ :: _, 0 => some (p, 0)
  | _ :: q :: qs, n + 1 => selectBranch (q :: qs) n

theorem selectBranch_exists {α : Type} (ps : List α) (n : Nat) (hn : ps ≠ []) :
    ∃ p r, selectBranch ps n = some (p, r) := by
  induction ps generalizing n with
  | nil => exact (hn rfl).elim
  | cons p ps ih =>
    cases ps with
    | nil => exact ⟨p, n, rfl⟩
    | cons q qs =>
      cases n with
      | zero => exact ⟨p, 0, rfl⟩
      | succ n => exact ih n (by simp)

theorem selectBranch_mem {α : Type} {ps : List α} {n : Nat} {p : α} {r : Nat}
    (chosen : selectBranch ps n = some (p, r)) : p ∈ ps := by
  induction ps generalizing n with
  | nil => simp [selectBranch] at chosen
  | cons h rest ih =>
    cases rest with
    | nil => simp_all [selectBranch]
    | cons g gs =>
      cases n with
      | zero => simp_all [selectBranch]
      | succ n => exact List.mem_cons_of_mem _ (ih chosen)

theorem selectBranch_map {α β : Type} (f : α → β) (ps : List α) (n : Nat) :
    selectBranch (ps.map f) n =
      (selectBranch ps n).map (fun (p, r) => (f p, r)) := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q qs => cases n <;> first | rfl | exact ih _

theorem selectBranch_exact {α : Type} (ps : List α) (n : Nat) (hn : n < ps.length) :
    selectBranch ps n = some (ps[n], 0) := by
  induction ps generalizing n with
  | nil => simp at hn
  | cons p ps ih =>
    cases ps with
    | nil =>
      have eq : n = 0 := by simpa using hn
      subst n
      rfl
    | cons q qs =>
      cases n with
      | zero => rfl
      | succ n => exact ih n (by simpa using hn)

/-- Test successive exact indices, falling through to the last arm. Using an
index test lets a model-internal selector be compared without converting it
to an external natural number. -/
def selectArm {α : Type u} (atIndex : Nat → Bool) (index : Nat) : List α → Option α
  | [] => none
  | [last] => some last
  | first :: second :: rest =>
    if atIndex index then some first else selectArm atIndex (index + 1) (second :: rest)

theorem selectArm_exists {α : Type u} (atIndex : Nat → Bool) (index : Nat)
    (arms : List α) (nonempty : arms ≠ []) :
    ∃ arm, selectArm atIndex index arms = some arm ∧ arm ∈ arms := by
  induction arms generalizing index with
  | nil => exact (nonempty rfl).elim
  | cons first rest ih =>
    cases rest with
    | nil => exact ⟨first,rfl,by simp⟩
    | cons second tail =>
      cases h : atIndex index with
      | true => exact ⟨first,by simp [selectArm,h],by simp⟩
      | false =>
        obtain ⟨arm,chosen,mem⟩ := ih (index + 1) (by simp)
        exact ⟨arm,by simpa [selectArm,h] using chosen,List.mem_cons_of_mem _ mem⟩

/-- With an ordinary natural selector, exact-index dispatch selects the same
arm as the decrementing dispatcher. The latter also returns its residual. -/
theorem selectArm_nat {α : Type} (arms : List α) (n : Nat) :
    selectArm (fun index => decide (n = index)) 0 arms = (selectBranch arms n).map Prod.fst := by
  have shifted (arms : List α) (base n : Nat) :
      selectArm (fun index => decide (base + n = index)) base arms =
        (selectBranch arms n).map Prod.fst := by
    induction arms generalizing base n with
    | nil => rfl
    | cons first rest ih =>
      cases rest with
      | nil => rfl
      | cons second tail =>
        cases n with
        | zero => simp [selectArm,selectBranch]
        | succ n =>
          have positive : base + (n + 1) ≠ base := by omega
          have shift : base + (n + 1) = base + 1 + n := by omega
          have test : decide (base + (n + 1) = base) = false := decide_eq_false positive
          rw [selectArm,selectBranch]
          simp only [test,Bool.false_eq_true,ite_false]
          rw [shift]
          exact ih (base + 1) n
  simpa only [Nat.zero_add] using shifted arms 0 n

end OpenTuring.Compiler.Source
