/-
CGB2 finite-prefix execution and proof compilation.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see retained notice.
-/
module
public import OpenTuring.Calculus.CGB2.BeforeAX.Execution
open OpenTuring.Encoding.Pairing

@[expose] public section

/-! # Finite axiom prefixes at the original AX entry

The command and parser invariants hold for every finite axiom prefix.
Physical-machine simulation and the meaning of the entries belong to the consumer.
-/

namespace OpenTuring.Calculus.CGB2.BeforeAX

open OpenTuring.Calculus.CGB2
open OpenTuring.Machine.Simulation (Terminates)

/-- The original calculus extended by the entries of a finite prefix. -/
inductive Derives (E : AxiomPrefix Nat) : Nat → Prop
  | base {p : Nat} : CGB2Proof p → Derives E p
  | axiom {p : Nat} : p ∈ E.entries → Derives E p
  | mp {a b : Nat} : Derives E (cI a b) → Derives E a → Derives E b
  | gen (x : Nat) {a : Nat} : Derives E a → Derives E (cQ x a)

/-- The empty extension derives exactly the base calculus. -/
theorem Derives.empty_iff {formula : Nat} : Derives ⟨[]⟩ formula ↔ CGB2Proof formula := by
  constructor
  · intro proof
    induction proof with
    | base proof => exact proof
    | «axiom» member => cases member
    | mp _ _ implication premise => exact .mp implication premise
    | gen x _ body => exact .gen x body
  · exact Derives.base

def Inconsistent (E : AxiomPrefix Nat) : Prop := Derives E 1
def Consistent (E : AxiomPrefix Nat) : Prop := ¬ Inconsistent E

inductive StackValid (E : AxiomPrefix Nat) : Nat → Prop
  | zero : StackValid E 0
  | pair {x w : Nat} : Derives E x → StackValid E w → StackValid E (Cantor.pair x w)

def MemoryValid (E : AxiomPrefix Nat) (m : (Memory Nat)) : Prop :=
  Derives E m.t ∧ Derives E m.h ∧ StackValid E m.w

variable {E : AxiomPrefix Nat}

theorem StackValid.unpair {w : Nat} (hw : StackValid E w) :
    Derives E (Cantor.unpairLeft w) ∧ StackValid E (Cantor.unpairRight w) := by
  cases hw with
  | zero =>
    have hz : Cantor.pair 0 0 = 0 := rfl
    rw [← hz, Cantor.unpairLeft_pair, Cantor.unpairRight_pair]
    exact ⟨.base .ax0, .zero⟩
  | pair hx hw =>
    rw [Cantor.unpairLeft_pair, Cantor.unpairRight_pair]
    exact ⟨hx, hw⟩

theorem StackValid.fold {xs : List Nat} {w : Nat}
    (axioms : ∀ p ∈ xs, Derives E p) (valid : StackValid E w) :
    StackValid E (xs.foldr Cantor.pair w) := by
  induction xs with
  | nil => exact valid
  | cons p ps ih =>
    exact .pair (axioms p List.mem_cons_self)
      (ih (fun q member => axioms q (List.mem_cons_of_mem p member)))

theorem prefix_preserves {m : (Memory Nat)} (h : MemoryValid E m) : MemoryValid E ((prepare nativeOperations) E m) := by
  rcases E with ⟨entries⟩
  cases entries with
  | nil => exact h
  | cons p ps =>
    refine ⟨.axiom List.mem_cons_self, h.2.1, ?_⟩
    exact StackValid.fold (fun q member => .axiom (List.mem_cons_of_mem p member))
      (.pair h.1 h.2.2)

/-- The old command implementation remains sound for the extended derivability predicate. -/
private theorem base_step_preserves {cmd : (Command Nat)} {m out : (Memory Nat)}
    (hm : MemoryValid E m) (hs : (stepCommand nativeOperations ⟨[]⟩) cmd m = some out) : MemoryValid E out := by
  rcases hm with ⟨ht, hh, hw⟩
  cases cmd with
  | shift =>
    simp only [stepCommand, shiftMemory] at hs
    by_cases h1 : m.t + m.h = 1
    · rw [ite_eq_left h1] at hs; cases hs
    · rw [ite_eq_right h1] at hs
      cases Option.some.inj hs
      exact ⟨hh, hw.unpair.1, hw.unpair.2⟩
  | mp x =>
    simp only [stepCommand] at hs
    by_cases heq : m.h = cI m.t (m.d + x)
    · rw [ite_eq_left heq] at hs
      cases Option.some.inj hs
      exact ⟨.mp (heq ▸ hh) ht, .base .ax0, .pair (.base .ax0) hw⟩
    · rw [ite_eq_right heq] at hs
      cases Option.some.inj hs
      exact ⟨.base .ax0, .base .ax0, hw⟩
  | ax a x y =>
    simp only [stepCommand, axOutput, Option.some.injEq] at hs
    subst hs
    have hw0 := StackValid.pair ht hw
    have hw1 := StackValid.pair (Derives.gen m.d hh) hw0
    have hw2 := StackValid.pair
      (Derives.base (CGB2Proof.axA7 a (m.d + x) (m.h + y) m.d (Nat.le_add_right m.d x))) hw1
    have hw3 := StackValid.pair (Derives.base (CGB2Proof.axA2 (m.d + x) (m.h + y))) hw2
    have hw4 := StackValid.pair (Derives.base (CGB2Proof.axA5' a (m.d + x) (m.h + y))) hw3
    have hw5 := StackValid.pair (Derives.base (CGB2Proof.axA16 a (m.d + x) (m.h + y))) hw4
    refine ⟨?_, .base .ax0, hw5⟩
    by_cases hne : a ≠ m.d + x ∧ a ≠ m.h + y
    · rw [ite_eq_left hne]
      exact .base (CGB2Proof.axG a (m.d + x) (m.h + y) hne.1 hne.2)
    · rw [ite_eq_right hne]; exact .base .ax0

theorem step_preserves {cmd : (Command Nat)} {m out : (Memory Nat)}
    (hm : MemoryValid E m) (hs : (stepCommand nativeOperations) E cmd m = some out) : MemoryValid E out := by
  cases cmd with
  | shift => exact base_step_preserves (cmd := .shift) hm hs
  | mp x => exact base_step_preserves (cmd := .mp x) hm hs
  | ax a x y =>
    rw [stepCommand_ax_prepare] at hs
    exact base_step_preserves (cmd := .ax a x y) (prefix_preserves hm) hs

private theorem base_halt_inconsistent {cmd : (Command Nat)} {m : (Memory Nat)}
    (hm : MemoryValid E m) (hs : (stepCommand nativeOperations ⟨[]⟩) cmd m = none) : Inconsistent E := by
  rcases hm with ⟨ht, hh, _⟩
  cases cmd with
  | shift =>
    simp only [stepCommand, shiftMemory] at hs
    by_cases heq : m.t + m.h = 1
    · have h1 : m.t = 1 ∨ m.h = 1 := by omega
      rcases h1 with h | h
      · change Derives E 1; rwa [← h]
      · change Derives E 1; rwa [← h]
    · rw [ite_eq_right heq] at hs; cases hs
  | mp x =>
    simp only [stepCommand] at hs
    split at hs <;> cases hs
  | ax a x y => cases hs

theorem halt_inconsistent {cmd : (Command Nat)} {m : (Memory Nat)}
    (hm : MemoryValid E m) (hs : (stepCommand nativeOperations) E cmd m = none) : Inconsistent E := by
  cases cmd with
  | shift => exact base_halt_inconsistent (cmd := .shift) hm hs
  | mp x => exact base_halt_inconsistent (cmd := .mp x) hm hs
  | ax a x y =>
    rw [stepCommand_ax_prepare] at hs
    exact base_halt_inconsistent (cmd := .ax a x y) (prefix_preserves hm) hs

theorem parsedOutput_preserves {cmd : (Command Nat)} {tail : Nat} {m out : (Memory Nat)}
    (valid : MemoryValid E out) : MemoryValid E ((parsedOutput nativeOperations) cmd tail m out).2 := by
  cases cmd with
  | shift | mp => exact valid
  | ax a x y =>
    simp only [parsedOutput]
    split
    · exact ⟨.base .ax0, .base .ax0, valid.2.2⟩
    · exact valid

theorem parsed_preserves {code pl : Nat} {m out : (Memory Nat)}
    (hm : MemoryValid E m) (hs : (stepWord nativeOperations) E code m = some (pl, out)) : MemoryValid E out := by
  rw [stepWord, Option.map_eq_some_iff] at hs
  obtain ⟨result, ran, output⟩ := hs
  have valid := parsedOutput_preserves (m := m) (cmd := ((decodeStep nativeOperations) code).1)
    (tail := ((decodeStep nativeOperations) code).2) (step_preserves hm ran)
  simpa only [output] using valid

theorem parsed_halt_inconsistent {code : Nat} {m : (Memory Nat)}
    (hm : MemoryValid E m) (hs : (stepWord nativeOperations) E code m = none) : Inconsistent E := by
  rw [stepWord, Option.map_eq_none_iff] at hs
  exact halt_inconsistent hm hs

/-- Soundness of the entire exhaustive search, for every finite axiom prefix. -/
theorem inconsistent_of_enumeratorHalts (h : EnumeratorHalts E) : Inconsistent E := by
  have aux : ∀ st : (EnumeratorState Nat), Terminates ((stepEnumerator nativeOperations) E) st → MemoryValid E st.mem → Inconsistent E := by
    intro st terminated
    induction terminated with
    | @stop s hs =>
      intro valid
      unfold stepEnumerator at hs
      cases hc : (stepWord nativeOperations) E (if s.pl = 0 then Cantor.pair 0 s.np else s.pl - 1) s.mem with
      | none => exact parsed_halt_inconsistent valid hc
      | some result =>
        rcases result with ⟨pl, mem⟩
        rw [hc] at hs; cases hs
    | @advance s s' hs _ ih =>
      intro valid
      unfold stepEnumerator at hs
      cases hc : (stepWord nativeOperations) E (if s.pl = 0 then Cantor.pair 0 s.np else s.pl - 1) s.mem with
      | none => rw [hc] at hs; cases hs
      | some result =>
        rcases result with ⟨pl, mem⟩
        rw [hc] at hs
        cases Option.some.inj hs
        exact ih (parsed_preserves valid hc)
  exact aux (initialState nativeOperations) h ⟨.base .ax0, .base .ax0, .zero⟩

theorem enumerator_nonhalting_of_consistent (h : Consistent E) : ¬ EnumeratorHalts E :=
  fun stopped => h (inconsistent_of_enumeratorHalts stopped)

end OpenTuring.Calculus.CGB2.BeforeAX
