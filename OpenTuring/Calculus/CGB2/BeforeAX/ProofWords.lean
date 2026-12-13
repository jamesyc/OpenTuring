/-
CGB2 finite-prefix execution and proof compilation.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see retained notice.
-/
module
public import OpenTuring.Calculus.CGB2.BeforeAX.StackMacros
public import OpenTuring.Calculus.CGB2.BeforeAX.Core
open OpenTuring.Encoding.Pairing

@[expose] public section

/-! # Compile derivations of the extended calculus to finite command words

All stack-extension counts and GEN cleanup follow the finite prefix length.
This proof keeps arbitrary stack tails and registers symbolic throughout.
-/

namespace OpenTuring.Calculus.CGB2.BeforeAX
open OpenTuring.Calculus.CGB2

def StackExtension : Nat → Nat → Nat → Prop
  | 0, out, original => out = original
  | k + 1, out, original => ∃ x rest, out = Cantor.pair x rest ∧ StackExtension k rest original

theorem extension_zero (W : Nat) : StackExtension 0 W W := rfl

theorem extension_cons {k out original : Nat} (x : Nat)
    (h : StackExtension k out original) : StackExtension (k + 1) (Cantor.pair x out) original :=
  ⟨x, out, rfl, h⟩

theorem extension_fold (xs : List Nat) (W : Nat) :
    StackExtension xs.length (xs.foldr Cantor.pair W) W := by
  induction xs with
  | nil => exact extension_zero W
  | cons x xs ih => exact extension_cons x ih

def extraStack (E : AxiomPrefix Nat) (W : Nat) : Nat :=
  (E.entries ++ [0]).foldr Cantor.pair W

theorem extraStack_ext (E : AxiomPrefix Nat) (W : Nat) :
    StackExtension (E.entries.length + 1) (extraStack E W) W := by
  have ext := extension_fold (E.entries ++ [0]) W
  rw [List.length_append] at ext
  exact ext

theorem extraStack_tail_ext (E : AxiomPrefix Nat) (W : Nat) :
    StackExtension E.entries.length (Cantor.unpairRight (extraStack E W)) W := by
  rcases E with ⟨entries⟩
  cases entries with
  | nil => simp [extraStack, StackExtension]
  | cons p ps =>
    have ext := extension_fold (ps ++ [0]) W
    rw [List.length_append] at ext
    simpa only [extraStack, List.cons_append, List.foldr_cons, Cantor.unpairRight_pair,
      List.length_cons, List.length_nil] using ext

def popRepeated (E : AxiomPrefix Nat) : Nat → List (Command Nat)
  | 0 => []
  | k + 1 => popWord E ++ popRepeated E k

variable {E : AxiomPrefix Nat}

theorem popRepeated_ok (k : Nat) :
    ∀ out original t h : Nat, StackExtension k out original →
      ∃ h' : Nat, RunsToOrHalts nativeOperations E (popRepeated E k) ⟨t, out, 0, h⟩ ⟨t, original, 0, h'⟩ := by
  induction k with
  | zero =>
    intro out original t h heq
    subst heq
    exact ⟨h, RunsToOrHalts.nil _⟩
  | succ k ih =>
    intro out original t h ⟨x, rest, heq, ext⟩
    subst heq
    obtain ⟨h', ran⟩ := ih rest original t x ext
    exact ⟨h', RunsToOrHalts.append (popWord_ok t x rest 0 h) ran⟩

theorem popStack_ok (k out x W t h : Nat) (ext : StackExtension k out (Cantor.pair x W)) :
    RunsToOrHalts nativeOperations E (popRepeated E k ++ popWord E) ⟨t, out, 0, h⟩ ⟨t, W, 0, x⟩ := by
  obtain ⟨h', ran⟩ := popRepeated_ok k out (Cantor.pair x W) t h ext
  exact RunsToOrHalts.append ran (popWord_ok t x W 0 h')

/-- Set up the original AX parameters without changing its state-dependent parser. -/
theorem axSetup (E : AxiomPrefix Nat) (a d h u : Nat) (hu : u ≤ d) :
    ∃ cs : List (Command Nat), ∀ W : Nat,
      let w0 := extraStack E W
      let w1 := Cantor.pair (cQ u 0) w0
      let w2 := Cantor.pair (cAxA7 a d h u) w1
      let w3 := Cantor.pair (cAxA2 d h) w2
      let w4 := Cantor.pair (cAxA5' a d h) w3
      let w5 := Cantor.pair (cAxA16 a d h) w4
      let t := if a ≠ d ∧ a ≠ h then cAxG a d h else 0
      RunsToOrHalts nativeOperations E cs ⟨0, W, 0, 0⟩ ⟨t, w5, 0, 0⟩ := by
  by_cases hu0 : u = 0
  · subst hu0
    refine ⟨[.ax a d h], fun W => ?_⟩
    exact RunsToOrHalts.cons (by simp [stepCommand_ax, axOutput, extraStack, List.foldr_append]) (RunsToOrHalts.nil _)
  · have hne : (0 : Nat) ≠ cI 0 u := by unfold cI; omega
    have hadd : u + (d - u) = d := by omega
    refine ⟨[.mp u, .ax a (d - u) h], fun W => ?_⟩
    refine RunsToOrHalts.cons (y := ⟨0, W, u, 0⟩) (by simp [stepCommand, hne]) ?_
    exact RunsToOrHalts.cons (by simp [stepCommand_ax, axOutput, extraStack, List.foldr_append, hadd]) (RunsToOrHalts.nil _)

/-- A proof word works over every stack tail, leaving only a bounded stack extension. -/
def Compiles (E : AxiomPrefix Nat) (formula : Nat) : Prop :=
  ∃ (cs : List (Command Nat)) (k : Nat), ∀ W : Nat, ∃ out h : Nat,
    StackExtension k out W ∧ RunsToOrHalts nativeOperations E cs ⟨0, W, 0, 0⟩ ⟨formula, out, 0, h⟩

theorem compiles_zero : Compiles E 0 :=
  ⟨[], 0, fun W => ⟨W, 0, extension_zero W, RunsToOrHalts.nil _⟩⟩

/-- The axiom stack is kept as a list until the numerical encoding boundary. -/
def axiomEntries (E : AxiomPrefix Nat) (a d h u : Nat) : List Nat :=
  [cAxA16 a d h, cAxA5' a d h, cAxA2 d h, cAxA7 a d h u,
    cQ u 0] ++ E.entries

/-- Extract any entry from a finite stack prefix. The bottom zero keeps the
second SHIFT from discarding the unknown tail; arbitrary incoming top and hypothesis
registers are allowed, with an earlier legitimate halt still permitted. -/
theorem extract_entry {formula : Nat} (xs : List Nat) (member : formula ∈ xs) :
    ∃ cs k, ∀ W t h, ∃ out h', StackExtension k out W ∧
      RunsToOrHalts nativeOperations E cs ⟨t, (xs ++ [0]).foldr Cantor.pair W, 0, h⟩ ⟨formula, out, 0, h'⟩ := by
  induction xs with
  | nil => simp at member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with rfl | later
    · cases xs with
      | nil => exact ⟨[.shift, .shift], 0, fun W t h =>
          ⟨W, 0, extension_zero W, tailOk_shift_step (tailOk_shift_step (RunsToOrHalts.nil _))⟩⟩
      | cons y ys => exact ⟨[.shift, .shift], (ys ++ [0]).length, fun W t h =>
          ⟨(ys ++ [0]).foldr Cantor.pair W, y, extension_fold _ W,
            tailOk_shift_step (tailOk_shift_step (RunsToOrHalts.nil _))⟩⟩
    · obtain ⟨cs, k, run⟩ := ih later
      refine ⟨.shift :: cs, k, fun W t h => ?_⟩
      obtain ⟨out, h', ext, tail⟩ := run W h x
      exact ⟨out, h', ext, tailOk_shift_step tail⟩

theorem compiles_entry (a d h u : Nat) (hu : u ≤ d) {formula : Nat}
    (member : formula ∈ axiomEntries E a d h u) : Compiles E formula := by
  obtain ⟨wax, runAX⟩ := axSetup E a d h u hu
  obtain ⟨cs, k, run⟩ := extract_entry (E := E) _ member
  refine ⟨wax ++ cs, k, fun W => ?_⟩
  obtain ⟨out, h', ext, tail⟩ := run W (if a ≠ d ∧ a ≠ h then cAxG a d h else 0) 0
  exact ⟨out, h', ext, RunsToOrHalts.append (runAX W) tail⟩

theorem compiles_a2 (d h : Nat) : Compiles E (cAxA2 d h) :=
  compiles_entry 0 d h 0 (Nat.zero_le _) (by simp [axiomEntries])

theorem compiles_a5 (a d h : Nat) : Compiles E (cAxA5' a d h) :=
  compiles_entry a d h 0 (Nat.zero_le _) (by simp [axiomEntries])

theorem compiles_a16 (a d h : Nat) : Compiles E (cAxA16 a d h) :=
  compiles_entry a d h 0 (Nat.zero_le _) (by simp [axiomEntries])

theorem compiles_a7 (a d h u : Nat) (hu : u ≤ d) : Compiles E (cAxA7 a d h u) :=
  compiles_entry a d h u hu (by simp [axiomEntries])

theorem compiles_gate (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) : Compiles E (cAxG a d h) := by
  obtain ⟨wax, hwax⟩ := axSetup E a d h 0 (Nat.zero_le d)
  refine ⟨wax, E.entries.length + 6, fun W => ?_⟩
  refine ⟨Cantor.pair (cAxA16 a d h) (Cantor.pair (cAxA5' a d h) (Cantor.pair (cAxA2 d h)
      (Cantor.pair (cAxA7 a d h 0) (Cantor.pair (cQ 0 0) (extraStack E W))))), 0,
    extension_cons _ (extension_cons _ (extension_cons _ (extension_cons _
      (extension_cons _ (extraStack_ext E W))))), ?_⟩
  have hw := hwax W
  dsimp only at hw
  rw [ite_eq_left ⟨had, hah⟩] at hw
  exact hw

theorem Compiles.mp (reset : Reset E) {a b : Nat}
    (left : Compiles E (cI a b)) (right : Compiles E a) : Compiles E b := by
  obtain ⟨w₁, k₁, hw1⟩ := left
  obtain ⟨w₂, k₂, hw2⟩ := right
  refine ⟨w₁ ++ reset.word ++ w₂ ++ (popRepeated E k₂ ++ popWord E) ++ [.mp b] ++ reset.word ++
    [.shift, .shift], k₁, fun W => ?_⟩
  obtain ⟨W₁, h₁, ext1, run1⟩ := hw1 W
  obtain ⟨W₂, h₂, ext2, run2⟩ := hw2 (Cantor.pair (cI a b) W₁)
  refine ⟨W₁, 0, ext1, ?_⟩
  have hA := RunsToOrHalts.append run1 (reset.runs (cI a b) W₁ 0 h₁)
  have hB := RunsToOrHalts.append hA run2
  have hC := RunsToOrHalts.append hB (popStack_ok k₂ W₂ (cI a b) W₁ a h₂ ext2)
  have hD : RunsToOrHalts nativeOperations E [.mp b] ⟨a, W₁, 0, cI a b⟩ ⟨b, Cantor.pair 0 W₁, b, 0⟩ :=
    RunsToOrHalts.cons (by simp [stepCommand]) (RunsToOrHalts.nil _)
  have hE := RunsToOrHalts.append hC hD
  have hF := RunsToOrHalts.append hE (reset.runs b (Cantor.pair 0 W₁) b 0)
  exact RunsToOrHalts.append hF (tailOk_shift_step (tailOk_shift_step (RunsToOrHalts.nil _)))

theorem Compiles.gen (reset : Reset E) (d : Nat) {a : Nat}
    (old : Compiles E a) : Compiles E (cQ d a) := by
  obtain ⟨wa, ka, hwa⟩ := old
  let wq : List (Command Nat) := [.shift, .ax 0 0 0, .shift, .shift, .shift, .shift, .shift, .shift]
  let wpre : List (Command Nat) := if d = 0 then wq else .mp d :: wq
  refine ⟨wa ++ reset.word ++ wpre ++ popRepeated E E.entries.length, ka, fun W => ?_⟩
  obtain ⟨W₁, h₁, ext1, run1⟩ := hwa W
  obtain ⟨h', cleanup⟩ := popRepeated_ok E.entries.length
    (Cantor.unpairRight (extraStack E W₁)) W₁ (cQ d a) (Cantor.unpairLeft (extraStack E W₁)) (extraStack_tail_ext E W₁)
  refine ⟨W₁, h', ext1, ?_⟩
  have hA := RunsToOrHalts.append run1 (reset.runs a W₁ 0 h₁)
  have hq : RunsToOrHalts nativeOperations E wq ⟨0, Cantor.pair a W₁, d, 0⟩
      ⟨cQ d a, Cantor.unpairRight (extraStack E W₁), 0, Cantor.unpairLeft (extraStack E W₁)⟩ := by
    refine tailOk_shift_step ?_
    refine RunsToOrHalts.cons (stepCommand_ax nativeOperations E 0 0 0 _) ?_
    have last := tailOk_shift_step (E := E) (t := cAxA7 0 d a d)
      (x := Cantor.unpairLeft (extraStack E W₁)) (w := Cantor.unpairRight (extraStack E W₁))
      (d := 0) (h := cQ d a) (RunsToOrHalts.nil _)
    simp only [Cantor.unpairLeft, Cantor.unpairRight, Cantor.pair_unpair] at last
    simp only [axOutput, Nat.add_zero, List.foldr_append, List.foldr_cons, List.foldr_nil]
    iterate 5 apply tailOk_shift_step
    simpa only [extraStack, Cantor.unpairLeft, Cantor.unpairRight,
      List.foldr_append, List.foldr_cons, List.foldr_nil] using last
  have hpre : RunsToOrHalts nativeOperations E wpre ⟨0, Cantor.pair a W₁, 0, 0⟩
      ⟨cQ d a, Cantor.unpairRight (extraStack E W₁), 0, Cantor.unpairLeft (extraStack E W₁)⟩ := by
    by_cases hd0 : d = 0
    · subst hd0; simpa [wpre] using hq
    · have hne : (0 : Nat) ≠ cI 0 d := by unfold cI; omega
      simp only [wpre, ite_eq_right hd0]
      exact RunsToOrHalts.cons (y := ⟨0, Cantor.pair a W₁, d, 0⟩)
        (by simp [stepCommand, hne]) hq
  exact RunsToOrHalts.append (RunsToOrHalts.append hA hpre) cleanup

theorem compiles_axiom {formula : Nat} (member : formula ∈ E.entries) : Compiles E formula :=
  compiles_entry 0 0 0 0 (Nat.zero_le _) (List.mem_append_right _ member)

theorem compiles_of_base (reset : Reset E)
    {formula : Nat} (proof : CGB2Proof formula) : Compiles E formula := by
  induction proof with
  | ax0 => exact compiles_zero
  | axA16 a d h => exact compiles_a16 a d h
  | axA5' a d h => exact compiles_a5 a d h
  | axA2 d h => exact compiles_a2 d h
  | axA7 a d h u hu => exact compiles_a7 a d h u hu
  | axG a d h had hah => exact compiles_gate a d h had hah
  | mp _ _ left right => exact Compiles.mp reset left right
  | gen d _ previous => exact Compiles.gen reset d previous

/-- Every derivation of the extended calculus has a uniform finite proof word. -/
theorem compiles_of_derives (reset : Reset E)
    {formula : Nat} (proof : Derives E formula) : Compiles E formula := by
  induction proof with
  | base proof => exact compiles_of_base reset proof
  | «axiom» member => exact compiles_axiom member
  | mp _ _ left right => exact Compiles.mp reset left right
  | gen d _ previous => exact Compiles.gen reset d previous

end OpenTuring.Calculus.CGB2.BeforeAX
