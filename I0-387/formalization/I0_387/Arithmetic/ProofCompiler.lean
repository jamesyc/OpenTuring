module
public import I0_387.Source.ArithmeticInterpret
public import I0_387.Arithmetic.ProofWordRuns

@[expose] public section

open OpenTuring.Search.CounterExpressions
namespace I0_387Native.ProofCommands

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal
open OpenTuring.ArithmeticSequence
open OpenTuring.Calculus.ProofCommands
open OpenTuring.Calculus.ProofCommands (Command ProofStore executeCommands)
open OpenTuring.Calculus.TaggedExpressions
open OpenTuring.Calculus.TaggedExpressions (modelCodes)
open OpenTuring.Search.CounterExpressions (modelTag)

variable {C : CalculusConfig}
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def CodedEffect (C : CalculusConfig) (word : V) (first last : ProofStore V) : Prop :=
  Runs C word (storeCode first) 0 ∨ Runs C word (storeCode first) (storeCode last)

theorem CodedEffect.append {a b full : V} {first mid last : ProofStore V}
    (before : CodedEffect C a first mid) (after : CodedEffect C b mid last)
    (joined : AppendedPrefix a b (lh b) full) : CodedEffect C full first last := by
  rcases before with halted | moved
  · exact Or.inl (halted.append (Runs.zero b) joined)
  · rcases after with halted | finished
    · exact Or.inl (moved.append halted joined)
    · exact Or.inr (moved.append finished joined)

/-- A word either reaches the NIP halt or pushes exactly one formula,
preserving the existing proof stack. -/
def Compiles (C : CalculusConfig) (f : V) : Prop :=
  ∃ word, Seq word ∧ ∀ tail, CodedEffect C word (neutral tail) (neutral (cantor f tail))

theorem Compiles.template {f : V} (word : List (Command V))
    (runs : ∀ tail, Effect C word (neutral tail) (neutral (cantor f tail))) : Compiles C f :=
  ⟨encodeTemplate word, encodeTemplate_seq word, fun tail => (runs tail).coded⟩

theorem Compiles.generalize {f : V} (proof : Compiles C f) (label : V) : Compiles C (modelTag 4 2 label f) := by
  obtain ⟨word, seq, effect⟩ := proof
  obtain ⟨full, joined⟩ := appendedSequence_exists seq (encodeTemplate (generalizeWord label))
  exact ⟨full, joined.sequence, fun tail => (effect tail).append
    (ProofCommands.generalize (C := C) label f tail).coded joined⟩

theorem Compiles.detach {a b : V} (premise : Compiles C a) (implication : Compiles C (modelTag 4 0 a b)) : Compiles C b := by
  obtain ⟨left, _, first⟩ := premise
  obtain ⟨right, seq, second⟩ := implication
  obtain ⟨loaded, both⟩ := appendedSequence_exists seq left
  obtain ⟨full, joined⟩ := appendedSequence_exists both.sequence (encodeTemplate (detachWord b))
  refine ⟨full, joined.sequence, fun tail => ?_⟩
  have stored := (second tail).append (first (cantor (modelTag 4 0 a b) tail)) both
  exact stored.append (ProofCommands.detach (C := C) a b tail).coded joined

private theorem neutral_code_defined : 𝚺ᴬ₁-Function₁[V] (fun tail => storeCode (neutral tail)) := by
  unfold storeCode neutral
  definability

theorem compiles_defined : 𝚺ᴬ_[3]-Predicate[V] (Compiles C : V → Prop) := by
  let read (v : Fin 2 → V) (tail : V) := CodedEffect C (v 0) (neutral tail) (neutral (cantor (v 1) tail))
  let encode (tail : V) := storeCode (neutral tail)
  let : 𝚺ᴬ₁-Function₁[V] encode := neutral_code_defined
  have execution := runs_definable (C := C) (V := V)
  have single : 𝚺ᴬ₁.Definable (V := V) (fun v : Fin 3 → V => read (v ·.succ) (v 0)) := by
    have tailIn : 𝚺ᴬ₁.DefinableFunction (V := V) (fun v : Fin 3 → V => encode (v 0)) :=
      Bounding.HierarchySymbol.DefinableFunction₁.comp (by definability)
    have tailOut : 𝚺ᴬ₁.DefinableFunction (V := V) (fun v : Fin 3 → V => encode (cantor (v 2) (v 0))) :=
      Bounding.HierarchySymbol.DefinableFunction₁.comp (by definability)
    have word : 𝚺ᴬ₁.DefinableFunction (V := V) (fun v : Fin 3 → V => v 1) := by definability
    exact Bounding.HierarchySymbol.Definable.or
      (Bounding.HierarchySymbol.DefinableRel₃.comp execution word tailIn
        (Bounding.HierarchySymbol.DefinableFunction.const 0))
      (Bounding.HierarchySymbol.DefinableRel₃.comp execution word tailIn tailOut)
  have arbitraryTail : 𝚷ᴬ_[2].Definable (V := V) (fun v : Fin 2 → V => ∀ tail, read v tail) :=
    Bounding.HierarchySymbol.Definable.all (single.of_lt (by decide))
  have higher : 𝚺ᴬ_[3].Definable (V := V) (fun v : Fin 2 → V => ∀ tail, read v tail) :=
    arbitraryTail.of_lt (by decide)
  apply Bounding.HierarchySymbol.Definable.exs
  exact Bounding.HierarchySymbol.Definable.and (by definability) higher

theorem compiles_source {f : V}
    (proof : I0_387.Source.Derives ArithmeticCalculus.constructors 0
      (C.choiceCode : V) (C.rankCode : V) C.order f) : Compiles C f := by
  induction proof with
  | zero => exact Compiles.template (C := C) (saveTop 0) fun tail => save_top 0 tail 0 0
  | choiceAx => exact Compiles.template (C := C) _ save_choice
  | rankAx => exact Compiles.template (C := C) _ save_rank
  | head a b c x member =>
    obtain ⟨word, moves⟩ := save_head (C := C) member
    exact Compiles.template word moves
  | guard a b c left right => exact Compiles.template (C := C) _ (save_bundle left right)
  | gen label _ ih => exact ih.generalize label
  | mp _ _ first second => exact first.detach second

private noncomputable abbrev wordRules (C : CalculusConfig) : NativeHilbert.Rules (modelCodes (V := V) 4) where
  Prov := Compiles C
  implies := Compiles.detach
  generalize label {_} proof := Compiles.generalize proof label
  head member := compiles_source ((NativeRules.rules (modelCodes 4) 0
    (C.choiceCode : V) (C.rankCode : V) C.order).head member)
  bundle left right := compiles_source ((NativeRules.rules (modelCodes 4) 0
    (C.choiceCode : V) (C.rankCode : V) C.order).bundle left right)

theorem compiles_derivation {f : V} (proof : C.Prov f) : Compiles C f :=
  ArithmeticCalculus.interpret C proof (wordRules C) (compiles_defined (C := C))
    (Compiles.template (saveTop 0) fun tail => save_top 0 tail 0 0)
    (Compiles.template _ save_choice) (Compiles.template _ save_rank)

private def opening : List (Command V) := .extra 1 :: saveTop 0

private noncomputable def initialTail (C : CalculusConfig) (s : ProofStore V) : V :=
  cantor (C.rankCode : V) (cantor (C.choiceCode : V) (cantor s.top s.stack))

private theorem opening_effect (s : ProofStore V) : Effect C opening s (neutral (initialTail C s)) := by
  have beginRun : Effect C [.extra 1] s
      ⟨(C.rankCode : V), cantor (C.choiceCode : V) (cantor s.top s.stack), 0, 0⟩ :=
    Effect.single rfl
  exact beginRun.append (save_top _ _ 0 0)

private def ending : List (Command V) := [.nip 0, .nip 0]

private theorem close (tail : V) : Runs C (encodeTemplate ending) (storeCode (neutral (cantor 1 tail))) 0 := by
  have code := template_runs (C := C) ending (some (neutral (cantor 1 tail)))
  have packed := (cantor_decode_iff (cantor (1 : V) tail) 1 tail).mpr rfl
  simpa [ending, neutral, executeCommands, execute, packed, resultCode] using code

/-- Each internal refutation yields one scheduled word that halts from
every incoming store. The leading EXTRA packet gives a fixed lower
bound for its candidate, independently of the refutation length. -/
theorem refutation_word (proof : C.Prov (1 : V)) :
    ∃ word, Seq word ∧ 0 < lh word ∧ znth word 0 = packModelCommand (.extra 1) 0 ∧
      ∀ s : ProofStore V, Runs C word (storeCode s) 0 := by
  obtain ⟨body, _, compiled⟩ := compiles_derivation proof
  let start := encodeTemplate (opening (V := V))
  let stop := encodeTemplate (ending (V := V))
  obtain ⟨afterOpen, entered⟩ := appendedSequence_exists (encodeTemplate_seq (opening (V := V))) body
  change AppendedPrefix start body (lh body) afterOpen at entered
  obtain ⟨whole, exited⟩ := appendedSequence_exists entered.sequence stop
  have startPos : (0 : V) < lh start := by simp [start, opening, encodeTemplate_length]
  have wholePos : (0 : V) < lh afterOpen := by
    rw [entered.length]
    exact startPos.trans_le (le_add_of_nonneg_right (by simp))
  have fullPos : (0 : V) < lh whole := by
    rw [exited.length]
    exact wholePos.trans_le (le_add_of_nonneg_right (by simp))
  refine ⟨whole, exited.sequence, fullPos, ?_, fun s => ?_⟩
  · rw [exited.first 0 wholePos, entered.first 0 startPos]
    exact encodeTemplate_head _ _
  · have before := (opening_effect (C := C) s).coded
    change CodedEffect C start s (neutral (initialTail C s)) at before
    rcases before.append (compiled (initialTail C s)) entered with halted | continued
    · exact halted.append (Runs.zero stop) exited
    · exact continued.append (close (initialTail C s)) exited

private theorem extra_candidate_bound (tail : V) : (7 : V) ≤ packModelCommand (.extra 1) tail := by
  have positive : (0 : V) < cantor 1 tail := by
    have diagonal : (0 : V) + 0 < 1 + tail := by
      simpa only [add_zero] using
        (show (0 : V) < 1 by simp).trans_le (le_add_of_nonneg_right (by simp))
    simpa only [cantor_zero] using cantor_diagonal_lt (0 : V) 0 1 tail diagonal
  have small : (3 : V) + 0 < 3 + cantor (1 : V) tail := by
    simpa only [add_comm] using add_lt_add_left positive 3
  have lower := cantor_diagonal_lt (3 : V) 0 3 (cantor 1 tail) small
  have degree : cantor (3 : V) 0 = 6 := by
    simpa only [show OpenTuring.Encoding.Pairing.Cantor.pair 3 0 = 6 from rfl, Nat.cast_ofNat, Nat.cast_zero] using
      (cantor_cast (V := V) 3 0).symm
  rw [degree] at lower
  exact succ_le_iff_lt.mpr lower

/-- The coded contradiction word fits the literal candidate enumeration
starting at the post-calibration entry. -/
theorem refutation_candidate (proof : C.Prov (1 : V)) :
    ∃ word writer, Seq word ∧ Iteration (queueWriter word) ⟪0, 0⟫ writer (lh word) ∧
      (7 : V) ≤ encodedQueueAt word writer 0 - 1 ∧ ∀ s : ProofStore V, Runs C word (storeCode s) 0 := by
  obtain ⟨word, sequence, nonempty, starts, effect⟩ := refutation_word proof
  obtain ⟨writer, written⟩ := queueWriter_exists word 0
  refine ⟨word, writer, sequence, written, ?_, effect⟩
  rw [encodedQueueAt_cons written nonempty, starts, packetWithTail_packModelCommand, add_tsub_cancel_right]
  exact extra_candidate_bound _

end I0_387Native.ProofCommands
