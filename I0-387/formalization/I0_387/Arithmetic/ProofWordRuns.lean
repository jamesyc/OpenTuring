module
public import I0_387.Arithmetic.ProofPackets
public import OpenTuring.Calculus.CommandQueues

@[expose] public section

namespace I0_387Native.ProofCommands

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal
open OpenTuring.Calculus.TaggedExpressions
open OpenTuring.ArithmeticSequence
open OpenTuring.Calculus.ProofCommands
open OpenTuring.Calculus.ProofCommands (Command ProofStore executeCommands executeCommands_append)

variable {C : CalculusConfig}
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def wordStep (C : CalculusConfig) (word state : V) : V :=
  ⟪π₁ state + 1, packetStep C (znth word (π₁ state)) (π₂ state)⟫

theorem wordStep_defined : 𝚺ᴬ₁-Function₂[V] (wordStep C : V → V → V) := by
  have read := packetStep_definable C
    (fun v : Fin 2 → V => znth (v 0) (π₁ (v 1))) (fun v => π₂ (v 1)) (by definability) (by definability)
  unfold wordStep
  definability

theorem wordStep_fixed (word : V) : 𝚺ᴬ₁-Function₁[V] (wordStep C word) := by
  have step := wordStep_defined (C := C) (V := V)
  definability

def Runs (C : CalculusConfig) (word start finish : V) : Prop :=
  ∃ history, Iteration (wordStep C word) ⟪0, start⟫ history (lh word) ∧ π₂ (znth history (lh word)) = finish

theorem next_value {word start history i : V}
    (run : Iteration (wordStep C word) ⟪0, start⟫ history (lh word)) (inside : i < lh word) :
    π₂ (znth history (i + 1)) = packetStep C (znth word i) (π₂ (znth history i)) := by
  have clock := run.clock (pi₁_pair _ _) (fun state => by simp [wordStep])
  simp only [run.advances i inside, wordStep, pi₂_pair, clock i (le_of_lt inside)]

/-- Compare a run against an arbitrary contiguous subword, for an
internally finite number of positions. Prefix and suffix use the same proof. -/
private theorem compare_slice {whole part fullTrace partTrace start middle offset : V}
    (full : Iteration (wordStep C whole) ⟪0, start⟫ fullTrace (lh whole))
    (localRun : Iteration (wordStep C part) ⟪0, middle⟫ partTrace (lh part))
    (starts : π₂ (znth fullTrace offset) = middle)
    (bounded : offset + lh part ≤ lh whole)
    (packets : ∀ i < lh part, znth whole (offset + i) = znth part i) :
    ∀ i ≤ lh part, π₂ (znth fullTrace (offset + i)) = π₂ (znth partTrace i) := by
  intro i
  induction i using ISigma1.sigma1_succ_induction with
  | zero => intro _; rw [add_zero, starts, localRun.begins, pi₂_pair]
  | succ i ih =>
    intro fits
    have earlier := succ_le_iff_lt.mp fits
    have inside : offset + i < lh whole := (add_lt_add_right earlier offset).trans_le bounded
    rw [← add_assoc, next_value full inside, next_value localRun earlier, packets i earlier, ih (le_of_lt earlier)]
  | hP => definability

theorem Runs.append {left right whole start middle finish : V}
    (first : Runs C left start middle) (last : Runs C right middle finish)
    (joined : AppendedPrefix left right (lh right) whole) : Runs C whole start finish := by
  obtain ⟨leftTrace, leftRun, boundary⟩ := first
  obtain ⟨rightTrace, rightRun, endpoint⟩ := last
  obtain ⟨history, fullRun⟩ := Iteration.exists (wordStep C whole) (wordStep_fixed (C := C) whole) ⟪0, start⟫ (lh whole)
  have atZero : π₂ (znth history 0) = start := by rw [fullRun.begins, pi₂_pair]
  have leftSize : (0 : V) + lh left ≤ lh whole := by rw [joined.length]; simp
  have leftPart := compare_slice fullRun leftRun atZero leftSize
    (fun i hi => by simpa only [zero_add] using joined.first i hi) (lh left) (le_refl _)
  have atJoin : π₂ (znth history (lh left)) = middle := by simpa only [zero_add, boundary] using leftPart
  have suffix := compare_slice fullRun rightRun atJoin (le_of_eq joined.length.symm) joined.last (lh right) (le_refl _)
  exact ⟨history, fullRun, joined.length.symm ▸ suffix.trans endpoint⟩

theorem Runs.zero (word : V) : Runs C word 0 0 := by
  obtain ⟨history, execution⟩ := Iteration.exists (wordStep C word) (wordStep_fixed (C := C) word) ⟪0, 0⟫ (lh word)
  refine ⟨history, execution, ?_⟩
  have halt : ∀ i ≤ lh word, π₂ (znth history i) = 0 := by
    intro i
    induction i using ISigma1.sigma1_succ_induction with
    | zero => intro _; simp [execution.begins]
    | succ i ih =>
      intro bound
      have earlier := succ_le_iff_lt.mp bound
      rw [next_value execution earlier, ih (le_of_lt earlier)]
      exact packetStep_zero (C := C) _
    | hP => definability
  exact halt _ (le_refl _)

theorem Runs.empty (store : V) : Runs C ∅ store store := by
  have history := Iteration.singleton (wordStep C ∅) ⟪0, store⟫
  refine ⟨_, by simpa only [lh_empty] using history, ?_⟩
  simp [history.begins]

theorem Runs.single (packet store : V) : Runs C (∅ ⁀' packet) store (packetStep C packet store) := by
  let word := (∅ : V) ⁀' packet
  have empty : Seq (∅ : V) := seq_empty
  have length : lh word = 1 := by simp [word, empty.lh_seqCons]
  have item : znth word 0 = packet := by simpa [word] using znth_append_last empty packet
  have beginRun := Iteration.singleton (wordStep C word) ⟪0, store⟫
  change Runs C word store (packetStep C packet store)
  refine ⟨_, by simpa only [length, zero_add] using beginRun.append, ?_⟩
  rw [length, ← zero_add (1 : V), beginRun.append_value, beginRun.begins]
  simp [wordStep, item]

private theorem execute_packet (cmd : Command V) (s : Option (ProofStore V)) :
    packetStep C (packModelCommand cmd 0) (resultCode s) = resultCode (s.bind (execute C cmd)) := by
  cases s with
  | none => simp [resultCode]
  | some store => exact packetStep_pack (C := C) cmd 0 store

theorem template_runs (word : List (Command V)) (s : Option (ProofStore V)) :
    Runs C (encodeTemplate word) (resultCode s) (resultCode (s.bind (executeCommands (execute C) word))) := by
  induction word using List.reverseRecOn with
  | nil =>
    have same : s.bind (executeCommands (execute C) []) = s := by cases s <;> rfl
    rw [same, encodeTemplate_nil]
    exact Runs.empty _
  | append_singleton word cmd ih =>
    let middle := s.bind (executeCommands (execute C) word)
    have single := Runs.single (C := C) (packModelCommand cmd 0) (resultCode middle)
    rw [execute_packet] at single
    have joined := ih.append single (appended_single (encodeTemplate_seq word))
    have binds : middle.bind (execute C cmd) = s.bind (executeCommands (execute C) (word ++ [cmd])) := by
      unfold middle
      rw [Option.bind_assoc]
      congr 1
      funext store
      rw [executeCommands_append]
      congr 1
      funext t
      cases outcome : execute C cmd t <;> simp [executeCommands, outcome]
    rw [encodeTemplate_snoc]
    simpa only [binds] using joined

theorem Effect.coded {word : List (Command V)} {first last : ProofStore V} (proof : Effect C word first last) :
    Runs C (encodeTemplate word) (storeCode first) 0 ∨
      Runs C (encodeTemplate word) (storeCode first) (storeCode last) := by
  have ran := template_runs (C := C) word (some first)
  rcases proof with halt | continuation
  · exact Or.inl (by simpa [halt, resultCode] using ran)
  · exact Or.inr (by simpa [continuation, resultCode] using ran)

theorem runs_definable : 𝚺ᴬ₁-Relation₃[V] (Runs C : V → V → V → Prop) := by
  have update := wordStep_defined (C := C) (V := V)
  have test : 𝚺ᴬ₁-Relation₃[V] (fun (word initial result : V) => ∃ history : V,
    Seq history ∧ lh history = lh word + 1 ∧ znth history 0 = ⟪0, initial⟫ ∧
    (∀ i < lh word, znth history (i + 1) = wordStep C word (znth history i)) ∧
    π₂ (znth history (lh word)) = result) := by definability
  change 𝚺ᴬ₁.Definable (V := V) (fun v : Fin 3 → V => Runs C (v 0) (v 1) (v 2))
  exact test.of_iff fun _ =>
    ⟨fun ⟨history, ran, result⟩ => ⟨history, ran.sequence, ran.size, ran.begins, ran.advances, result⟩,
      fun ⟨history, seq, size, begins, advances, result⟩ => ⟨history, ⟨seq, size, begins, advances⟩, result⟩⟩

end I0_387Native.ProofCommands
