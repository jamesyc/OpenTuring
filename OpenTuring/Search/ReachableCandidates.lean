module
public import OpenTuring.Search.ModelScheduler

@[expose] public section

/-! Reachability and invariant preservation for candidate-indexed searches in arithmetic models. -/
namespace OpenTuring.Search.ModelScheduler

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
  {atCode : M → M → M → Prop} {invariant : M → Prop}

/-- A continuing round preserves the invariant and carries only the residual
of the current input. The state and all counters are model numbers. -/
def Advances (atCode : M → M → M → Prop) (invariant : M → Prop) : Prop :=
  ∀ {index pending state}, atCode index pending state → invariant state →
    ∃ tail nextState, tail ≤ pendingInput index pending ∧
      atCode (nextIndex index pending) tail nextState ∧ invariant nextState

/-- Use a structured runtime state with arithmetic reachability. Only decoding
an encoded state must be the identity; other numbers can decode arbitrarily. -/
theorem advances_of_decode {S : Type*} (encode : S → M) (decode : M → S)
    (roundtrip : ∀ s, decode (encode s) = s) {atState : M → M → S → Prop} {valid : S → Prop}
    (advance : ∀ {n q s}, atState n q s → valid s →
      ∃ tail next, tail ≤ pendingInput n q ∧ atState (nextIndex n q) tail next ∧ valid next) :
    Advances (fun n q code => atState n q (decode code)) (fun code => valid (decode code)) := by
  intro n q code here good
  obtain ⟨tail, next, bound, reached, kept⟩ := advance here good
  exact ⟨tail, encode next, bound, by simpa only [roundtrip] using And.intro reached kept⟩

private def Bounded (atCode : M → M → M → Prop) (invariant : M → Prop)
    (index bound : M) : Prop :=
  ∃ pending state, pending ≤ bound ∧ atCode index pending state ∧ invariant state

private theorem bounded_definable
    (reachable : 𝚺ᴬ₁-Relation₃ atCode) (valid : 𝚺ᴬ₁-Predicate invariant)
    (index bound : M → M) (indexDef : 𝚺ᴬ₁-Function₁ index) (boundDef : 𝚺ᴬ₁-Function₁ bound) :
    𝚺ᴬ₁-Predicate (fun j => Bounded atCode invariant (index j) (bound j)) := by
  let := boundDef
  have fits : 𝚺ᴬ₁.Definable (fun v : Fin 3 → M => v 1 ≤ bound (v 2)) := by definability
  have here : 𝚺ᴬ₁.Definable (fun v : Fin 3 → M => atCode (index (v 2)) (v 1) (v 0)) :=
    Bounding.HierarchySymbol.DefinableRel₃.comp reachable
      (indexDef.retraction ![2]) (.var 1) (.var 0)
  exact (fits.and (here.and (valid.retraction (![0] : Fin 1 → Fin 3)))).exsCons.exsCons

private theorem drain
    (reachable : 𝚺ᴬ₁-Relation₃ atCode) (valid : 𝚺ᴬ₁-Predicate invariant)
    (advance : Advances atCode invariant) {index bound : M}
    (start : Bounded atCode invariant index bound) : Bounded atCode invariant index 0 := by
  have each : ∀ j ≤ bound, Bounded atCode invariant index (bound-j) := by
    intro j
    induction j using ISigma1.sigma1_succ_induction with
    | zero => simpa only [Arithmetic.sub_zero] using fun _ : (0 : M) ≤ bound => start
    | succ j ih =>
      intro fits
      have before := succ_le_iff_lt.mp fits
      obtain ⟨pending,state,limit,here,good⟩ := ih (le_of_lt before)
      by_cases empty : pending = 0
      · exact ⟨pending,state,by simp [empty],here,good⟩
      · obtain ⟨tail,newState,shorter,after,preserved⟩ := advance here good
        rw [pendingInput,ite_eq_right empty] at shorter
        rw [nextIndex,ite_eq_right empty] at after
        exact ⟨tail,newState,
          by simpa only [Arithmetic.sub_sub] using shorter.trans (tsub_le_tsub_right limit 1),
          after,preserved⟩
    | hP =>
      have graph := bounded_definable reachable valid (fun _ => index) (fun j => bound-j)
        (by definability) (by definability)
      definability
  simpa only [Arithmetic.sub_self] using each bound (le_refl _)

/-- If every reachable valid state advances, every later candidate can be
reached with an empty pending word and the invariant still satisfied. -/
theorem reaches_candidate
    (reachable : 𝚺ᴬ₁-Relation₃ atCode) (valid : 𝚺ᴬ₁-Predicate invariant)
    (advance : Advances atCode invariant) {first candidate initial : M}
    (start : atCode first 0 initial) (good : invariant initial) (later : first ≤ candidate) :
    ∃ state, atCode candidate 0 state ∧ invariant state := by
  have fresh {index : M} (h : Bounded atCode invariant index 0) :
      ∃ state, atCode index 0 state ∧ invariant state := by
    obtain ⟨pending,state,limit,here,validState⟩ := h
    have empty : pending = 0 := le_antisymm limit (Arithmetic.zero_le _)
    exact ⟨state,empty ▸ here,validState⟩
  have all : ∀ j : M, Bounded atCode invariant (first+j) 0 := by
    intro j
    induction j using ISigma1.sigma1_succ_induction with
    | zero => simpa only [add_zero] using (show Bounded atCode invariant first 0 from
        ⟨0,initial,le_rfl,start,good⟩)
    | succ j ih =>
      obtain ⟨state,here,good⟩ := fresh ih
      obtain ⟨tail,nextState,_,after,preserved⟩ := advance here good
      simp only [nextIndex,add_assoc] at after
      exact drain reachable valid advance ⟨tail,nextState,le_rfl,after,preserved⟩
    | hP =>
      exact bounded_definable reachable valid (fun j => first+j) (fun _ => 0)
        (by definability) (by definability)
  exact fresh ((add_tsub_self_of_le later) ▸ all (candidate-first))

/-- Unbounded invariant-preserving reachability contradicts any bound on
the candidate index induced by a halting trace. -/
theorem not_halting_of_advances {halts : Prop}
    (reachable : 𝚺ᴬ₁-Relation₃ atCode) (valid : 𝚺ᴬ₁-Predicate invariant)
    (advance : Advances atCode invariant) {first initial : M}
    (start : atCode first 0 initial) (good : invariant initial)
    (bounded : halts → ∃ b : M, ∀ index pending state, atCode index pending state → index ≤ b) :
    ¬halts := by
  intro halted
  obtain ⟨bound,limit⟩ := bounded halted
  have later : first ≤ first+(bound+1) := le_add_of_nonneg_right (Arithmetic.zero_le _)
  obtain ⟨state,here,_⟩ := reaches_candidate reachable valid advance start good later
  have beyond : bound < first+(bound+1) :=
    (lt_add_one bound).trans_le (le_add_of_nonneg_left (Arithmetic.zero_le _))
  exact (not_lt_of_ge (limit _ _ _ here)) beyond

end OpenTuring.Search.ModelScheduler
