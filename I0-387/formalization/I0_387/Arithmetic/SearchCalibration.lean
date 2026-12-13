module
public import I0_387.Arithmetic.SearchRuntime

@[expose] public section

namespace I0_387Native.Search
open OpenTuring.Search.ModelScheduler (pendingInput nextIndex)
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal
open OpenTuring.ArithmeticSequence OpenTuring.Calculus.ProofCommands
open OpenTuring.Search.CounterExpressions (arithmeticCompare_defined)
open ProofCommands
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {C : CalculusConfig} {H : Prop} (R : Runtime (V := V) C H)

private theorem contradiction_on_candidate {word writer : V} {s : ProofStore V}
    (written : Iteration (queueWriter word) ⟪0, 0⟫ writer (lh word))
    (fresh : R.At (encodedQueueAt word writer 0 - 1) 0 s)
    (ran : Runs C word (storeCode s) 0)
    (never : ¬H) : False := by
  obtain ⟨history, execution, ended⟩ := ran
  let candidate := encodedQueueAt word writer 0 - 1
  let index (j : V) := if j = 0 then candidate else candidate + 1
  let queue (j : V) := if j = 0 then 0 else encodedQueueAt word writer j
  let code (j : V) := π₂ (znth history j)
  have payload (j : V) (inside : j < lh word) : pendingInput (index j) (queue j) =
      packetWithTail (znth word j) (encodedQueueAt word writer (j + 1)) := by
    have unpacked := encodedQueueAt_cons written inside
    by_cases zero : j = 0
    · subst j
      simp [index, queue, pendingInput, candidate, unpacked, add_tsub_cancel_right]
    · have live : encodedQueueAt word writer j ≠ 0 := by rw [unpacked]; simp
      simp [index, queue, pendingInput, zero, live, unpacked, add_tsub_cancel_right]
  have next (j : V) (inside : j < lh word) : nextIndex (index j) (queue j) = index (j + 1) := by
    have live : encodedQueueAt word writer j ≠ 0 := by rw [encodedQueueAt_cons written inside]; simp
    by_cases zero : j = 0 <;> simp [nextIndex, index, queue, zero, live]
  have sync : ∀ j ≤ lh word, R.At (index j) (queue j) (storeDecode (code j)) ∧
      storeCode (storeDecode (code j)) = code j := by
    intro j
    induction j using ISigma1.sigma1_succ_induction with
    | zero =>
      intro _
      simp only [index, queue, code, if_pos rfl, execution.begins, pi₂_pair, storeDecode_code]
      exact ⟨fresh, trivial⟩
    | succ j ih =>
      intro fits
      have earlier := succ_le_iff_lt.mp fits
      obtain ⟨atPacket, canonical⟩ := ih (le_of_lt earlier)
      obtain ⟨cmd, oldTail, unpacked⟩ := packModelCommand_surjective (znth word j)
      let tail := encodedQueueAt word writer (j + 1)
      have exactPacket : packModelCommand cmd tail = pendingInput (index j) (queue j) := by
        rw [payload j earlier, ← unpacked, packetWithTail_packModelCommand]
      have run := Search.run R atPacket cmd exactPacket
      cases effect : execute C cmd (storeDecode (code j)) with
      | none => exact (never (by simpa only [effect, outcome] using run)).elim
      | some after =>
        have result : code (j + 1) = storeCode after := by
          change π₂ (znth history (j + 1)) = storeCode after
          rw [ProofCommands.next_value execution earlier, ← unpacked]
          change ProofCommands.packetStep C (packModelCommand cmd oldTail) (code j) = storeCode after
          rw [← canonical, packetStep_pack, effect]
          rfl
        have boundary : R.At (index (j + 1)) (queue (j + 1)) after := by
          simpa only [effect, outcome, next j earlier, queue, if_neg (show j + 1 ≠ 0 by simp), tail] using run
        rw [result, storeDecode_code]
        exact ⟨boundary, rfl⟩
    | hP =>
      have turn : 𝚺ᴬ₁-Function₁[V] index := arithmeticCompare_defined (fun v : Fin 1 → V => v 0)
        (fun _ => 0) (fun _ => candidate) (fun _ => candidate + 1)
        (by definability) (by definability) (by definability) (by definability)
      have pending : 𝚺ᴬ₁-Function₁[V] queue := arithmeticCompare_defined (fun v : Fin 1 → V => v 0)
        (fun _ => 0) (fun _ => 0) (fun v => encodedQueueAt word writer (v 0))
        (by definability) (by definability) (by definability) (encodedQueueAt_definable word writer)
      have state : 𝚺ᴬ₁-Function₁[V] code := by unfold code; definability
      have recode : 𝚺ᴬ₁-Function₁[V] (fun j => storeCode (storeDecode (code j))) := by
        unfold storeCode storeDecode
        definability
      have boundary := Bounding.HierarchySymbol.DefinableRel₃.comp
        R.at_defined turn pending state
      have canonical : 𝚺ᴬ₁.Definable (V := V)
          (fun v : Fin 1 → V => storeCode (storeDecode (code (v 0))) = code (v 0)) := by
        have equal : 𝚺ᴬ₁.Definable (V := V) (fun v : Fin 2 → V => v 0 = v 1) :=
          Bounding.HierarchySymbol.Definable.equal' 0 1
        let fields : Fin 2 → (Fin 1 → V) → V :=
          ![fun v => storeCode (storeDecode (code (v 0))), fun v => code (v 0)]
        exact equal.substitution (f := fields) (by
          intro i
          cases i using Fin.cases with
          | zero => exact recode
          | succ i => exact Fin.cases state (fun j => j.elim0) i)
      have guard : 𝚷ᴬ_[1].Definable (V := V) (fun v : Fin 1 → V => v 0 ≤ lh word) := by
        definability
      exact Bounding.HierarchySymbol.Definable.imp guard (boundary.and canonical)
  obtain ⟨_, canonical⟩ := sync (lh word) (le_refl _)
  exact storeCode_nonzero _ (canonical.trans ended)

/-- The proof compiler supplies a halting word whose candidate the runtime can reach. -/
def CompilesFrom (C : CalculusConfig) (first : V) : Prop :=
  C.Prov (1 : V) → ∃ word writer, Seq word ∧
    Iteration (queueWriter word) ⟪0, 0⟫ writer (lh word) ∧
    first ≤ encodedQueueAt word writer 0 - 1 ∧ ∀ s : ProofStore V, Runs C word (storeCode s) 0

include R in
theorem refutation_implies_halting (compile : CompilesFrom C R.first) (proof : C.Prov (1 : V)) : H := by
  classical
  by_contra never
  obtain ⟨word,writer,_,written,later,halts⟩ := compile proof
  obtain ⟨store,fresh,_⟩ := visits R later (advances R never) (by definability) trivial
  exact contradiction_on_candidate R written fresh (halts store) never

include R in
theorem halting_iff (compile : CompilesFrom C R.first) : H ↔ C.Prov (1 : V) := by
  classical
  exact ⟨fun h => by
    by_contra consistent
    exact not_halting_of_consistent R consistent h, refutation_implies_halting R compile⟩

theorem pa_calibration (C : CalculusConfig) (φ : ArithmeticSentence)
    (runtime : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      Runtime (V := M) C (φ.Evalb (![] : Fin 0 → M)))
    (compile : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], CompilesFrom C (runtime M).first) :
    𝗣𝗔 ⊢ φ 🡘 C.refutable.val := by
  apply Arithmetic.complete.{0} 𝗣𝗔 _
  intro M _ _
  have equivalence := halting_iff (runtime M) (compile M)
  simpa only [models_iff, Semiformula.Realize, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq, ←Semiformula.Evalb.eq_1, CalculusConfig.refutable_eval] using equivalence

end I0_387Native.Search
