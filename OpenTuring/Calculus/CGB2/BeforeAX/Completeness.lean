/-
Finite-prefix CGB2 enumeration and proof-word completeness.
Copyright (c) 2026 Google LLC. Released under Apache 2.0.
-/
module
public import OpenTuring.Calculus.CGB2.BeforeAX.ProofWords
open OpenTuring.Encoding.Pairing

@[expose] public section

/-! # Completeness of the before-AX numerical enumerator

The parser and exhaustive candidate schedule are unchanged. The proof word
compiler uses the finite prefix and its proved reset capability.
-/

namespace OpenTuring.Calculus.CGB2.BeforeAX
open OpenTuring.Calculus.CGB2
open OpenTuring.Machine.Simulation (Terminates)

variable {E : AxiomPrefix Nat}

private theorem tailOk_none_of_append {a b : List (Command Nat)} {x y : (Memory Nat)}
    (first : RunsToOrHalts nativeOperations E a x y) (second : runCommands nativeOperations E b y = none) :
    runCommands nativeOperations E (a ++ b) x = none := by
  rw [runCommands_append]
  rcases first with stopped | ran
  · rw [stopped]; rfl
  · rw [ran]; exact second

/-- One encoded command executes exactly one command step. This single
commuting-square lemma handles the parser's state-dependent AX operand;
word correctness then needs only induction on the command list. -/
theorem enumStep_encode_cons (cmd : (Command Nat)) (cs : List (Command Nat)) (np : Nat) (m : (Memory Nat)) :
    (stepEnumerator nativeOperations) E ⟨np, encodeWordAt nativeOperations m.d (cmd :: cs), m⟩ =
      ((stepCommand nativeOperations) E cmd m).map (fun out => ⟨np, encodeWordAt nativeOperations out.d cs, out⟩) := by
  cases cmd with
  | shift =>
    by_cases halt : m.t + m.h = 1 <;>
      simp [stepEnumerator, stepWord, parsedOutput, encodeWordAt, consCommand, decode_wrap, stepCommand, shiftMemory, halt]
  | mp x =>
    by_cases matchHyp : m.h = cI m.t (m.d + x) <;>
      simp [stepEnumerator, stepWord, parsedOutput, encodeWordAt, consCommand, decode_wrap, stepCommand, matchHyp]
  | ax a x y =>
    by_cases extra : a = m.d + x <;>
      simp [stepEnumerator, stepWord, parsedOutput, encodeWordAt, consCommand, decode_wrap, stepCommand_ax, axOutput, extra]

private theorem terminates_of_word_none (cs : List (Command Nat)) (np : Nat) (m : (Memory Nat))
    (hnone : runCommands nativeOperations E cs m = none) :
    Terminates ((stepEnumerator nativeOperations) E) ⟨np, encodeWordAt nativeOperations m.d cs, m⟩ := by
  induction cs generalizing m with
  | nil => simp [runCommands] at hnone
  | cons cmd cs ih =>
    have edge := enumStep_encode_cons (E := E) cmd cs np m
    cases ran : (stepCommand nativeOperations) E cmd m with
    | none => exact .stop (by simpa only [ran, Option.map_none] using edge)
    | some out =>
      exact .advance (by simpa only [ran, Option.map_some] using edge)
        (ih out (by simpa only [runCommands, ran, Option.bind_some] using hnone))

private theorem decoded_tail_le (code : Nat) : ((decodeStep nativeOperations) code).2 ≤ code := by
  unfold decodeStep
  dsimp only
  by_cases h0 : Cantor.unpairLeft code = 0
  · rw [ite_eq_left h0]; exact Cantor.unpair_right_le code
  · rw [ite_eq_right h0]
    by_cases h1 : Cantor.unpairLeft code = 1
    · rw [ite_eq_left h1]; exact Nat.le_trans (Cantor.unpair_right_le (Cantor.unpairRight code)) (Cantor.unpair_right_le code)
    · rw [ite_eq_right h1]
      exact Nat.le_trans (Cantor.unpair_right_le (Cantor.unpairRight (Cantor.unpairRight code))) (Nat.le_trans (Cantor.unpair_right_le (Cantor.unpairRight code))
        (Cantor.unpair_right_le code))

theorem parsedOutput_tail_le (cmd : (Command Nat)) (tail : Nat) (m out : (Memory Nat)) :
    ((parsedOutput nativeOperations) cmd tail m out).1 ≤ tail := by
  cases cmd with
  | shift | mp => exact Nat.le_refl _
  | ax a x y =>
    simp only [parsedOutput]
    split
    · exact Cantor.unpair_right_le _
    · exact Nat.le_refl _

private theorem parsed_tail_le {code pl' : Nat} {m m' : (Memory Nat)}
    (h : (stepWord nativeOperations) E code m = some (pl', m')) : pl' ≤ code := by
  rw [stepWord, Option.map_eq_some_iff] at h
  obtain ⟨out, _, output⟩ := h
  have bound := parsedOutput_tail_le ((decodeStep nativeOperations) code).1 ((decodeStep nativeOperations) code).2 m out
  rw [output] at bound
  exact Nat.le_trans bound (decoded_tail_le code)

private theorem enumStep_fields {st out : (EnumeratorState Nat)} (ran : (stepEnumerator nativeOperations) E st = some out) :
    out.np = (if st.pl = 0 then st.np + 1 else st.np) ∧
    out.pl ≤ (if st.pl = 0 then Cantor.pair 0 st.np else st.pl - 1) := by
  rw [stepEnumerator, Option.map_eq_some_iff] at ran
  obtain ⟨⟨pl, mem⟩, step, rfl⟩ := ran
  exact ⟨rfl, parsed_tail_le step⟩

private theorem drain_proof_list (pl np : Nat) (m : (Memory Nat)) :
    Terminates ((stepEnumerator nativeOperations) E) ⟨np, pl, m⟩ ∨
    ∃ m' : (Memory Nat), (Terminates ((stepEnumerator nativeOperations) E) ⟨np, 0, m'⟩ →
      Terminates ((stepEnumerator nativeOperations) E) ⟨np, pl, m⟩) := by
  induction pl using Nat.strongRecOn generalizing m with
  | ind pl ih =>
    cases pl with
    | zero => exact Or.inr ⟨m, id⟩
    | succ pl' =>
      cases hst : (stepEnumerator nativeOperations) E ⟨np, pl' + 1, m⟩ with
      | none => exact Or.inl (Terminates.stop hst)
      | some st' =>
        have hst_eq : st'.np = np ∧ st'.pl ≤ pl' := by
          simpa only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            using enumStep_fields hst
        rcases st' with ⟨np1, pl1, m1⟩
        dsimp only at hst_eq
        rcases hst_eq with ⟨rfl, hle⟩
        rcases ih pl1 (by omega) m1 with ht | ⟨m', hrec⟩
        · exact Or.inl (Terminates.advance hst ht)
        · exact Or.inr ⟨m', fun h => Terminates.advance hst (hrec h)⟩

private theorem reaches_or_halts (target : Nat) (htgt : 2 ≤ target) :
    EnumeratorHalts E ∨
    ∃ m₀ : (Memory Nat), (Terminates ((stepEnumerator nativeOperations) E) ⟨target, 0, m₀⟩ → EnumeratorHalts E) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htgt
  induction d with
  | zero => exact Or.inr ⟨⟨0, 0, 0, 0⟩, id⟩
  | succ d ih =>
    rcases ih (by omega) with hhalt | ⟨m₀, hto⟩
    · exact Or.inl hhalt
    · cases hst : (stepEnumerator nativeOperations) E ⟨2 + d, 0, m₀⟩ with
      | none => exact Or.inl (hto (Terminates.stop hst))
      | some st' =>
        have hnp : st'.np = 2 + (d + 1) := by
          simpa only [↓reduceIte, Nat.add_assoc] using (enumStep_fields hst).1
        rcases st' with ⟨np1, pl1, m1⟩
        dsimp only at hnp
        subst hnp
        rcases drain_proof_list pl1 (2 + (d + 1)) m1 with ht | ⟨m', hrec⟩
        · exact Or.inl (hto (Terminates.advance hst ht))
        · exact Or.inr ⟨m', fun h => hto (Terminates.advance hst (hrec h))⟩


/-- Every refutation is eventually found by the modified numerical
enumerator when its finite prefix admits the supplied reset word. -/
theorem enumeratorHalts_of_inconsistent (reset : Reset E)
    (refutation : Inconsistent E) : EnumeratorHalts E := by
  obtain ⟨proofWord, _, proofRuns⟩ := compiles_of_derives reset refutation
  let mainWord : List (Command Nat) := proofWord ++ reset.word ++ [.shift, .shift]
  let resetWord : List (Command Nat) := reset.word ++ mainWord
  let N : Nat := (wrapCommand nativeOperations) (.ax 0 1 0) ((encodeWordAt nativeOperations) 0 resetWord)
  have hN : 2 ≤ N := Cantor.left_le 2 _
  obtain stopped | ⟨beforeShift, reaches⟩ := reaches_or_halts (E := E) (N + 1) (by omega)
  · exact stopped
  · apply reaches
    cases hs : (stepCommand nativeOperations) E .shift beforeShift with
    | none =>
      apply Terminates.stop
      simp [stepEnumerator, stepWord, decodeStep, Cantor.unpairLeft_pair, Cantor.unpairRight_pair, hs]
    | some m =>
      have firstStep : (stepEnumerator nativeOperations) E ⟨N + 1, 0, beforeShift⟩ = some ⟨N + 2, N + 1, m⟩ := by
        simp [stepEnumerator, stepWord, parsedOutput, decodeStep, Cantor.unpairLeft_pair, Cantor.unpairRight_pair, hs]
      refine Terminates.advance firstStep ?_
      let afterAX := (axOutput nativeOperations) E 0 1 0 m
      have axStep : (stepEnumerator nativeOperations) E ⟨N + 2, N + 1, m⟩ =
          some ⟨N + 2, encodeWordAt nativeOperations 0 resetWord, afterAX⟩ := by
        simp only [stepEnumerator, stepWord, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, N, decode_wrap, stepCommand_ax]
        rfl
      refine Terminates.advance axStep ?_
      refine terminates_of_word_none resetWord (N + 2) afterAX ?_
      obtain ⟨out, hypothesis, _, proofRun⟩ := proofRuns (Cantor.pair afterAX.t afterAX.w)
      have haltEnd : runCommands nativeOperations E [.shift, .shift] ⟨0, Cantor.pair 1 out, 0, 0⟩ = none := by
        simp [runCommands, stepCommand, shiftMemory]
      have mainStops : runCommands nativeOperations E mainWord ⟨0, Cantor.pair afterAX.t afterAX.w, 0, 0⟩ = none := by
        have proofAndPush : RunsToOrHalts nativeOperations E (proofWord ++ reset.word)
            ⟨0, Cantor.pair afterAX.t afterAX.w, 0, 0⟩ ⟨0, Cantor.pair 1 out, 0, 0⟩ :=
          RunsToOrHalts.append proofRun (reset.runs 1 out 0 hypothesis)
        exact tailOk_none_of_append proofAndPush haltEnd
      exact tailOk_none_of_append (reset.runs afterAX.t afterAX.w afterAX.d afterAX.h) mainStops

/-- Full abstract adequacy for the before-AX enumerator and its finite axiom extension. -/
theorem enumeratorHalts_iff_inconsistent (reset : Reset E) :
    EnumeratorHalts E ↔ Inconsistent E :=
  ⟨inconsistent_of_enumeratorHalts, enumeratorHalts_of_inconsistent reset⟩

theorem enumerator_nonhalting_iff_consistent (reset : Reset E) :
    (¬ EnumeratorHalts E) ↔ Consistent E :=
  not_congr (enumeratorHalts_iff_inconsistent reset)

end OpenTuring.Calculus.CGB2.BeforeAX
