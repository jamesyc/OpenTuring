module
public import OpenTuring.Arithmetic.Model.SigmaOne
public import OpenTuring.Arithmetic.Model.BinaryHistory.Syntax

@[expose] public section
namespace OpenTuring.Arithmetic.Model.BinaryHistory
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.Arithmetic.Model.IsSigmaOne

variable {n : ℕ} (a b i y : L_arith.Term (Empty ⊕ Fin n))

theorem unpack (r : L_arith.Term (Empty ⊕ Fin n)) : IsSigmaOne (fUnpack a b i y r) := by
  unfold fUnpack
  exact .existsVar (.existsVar (.conj (.conj (pair ..) (pair ..)) (pair ..)))

theorem step {N : ℕ} (M : TM N) : IsSigmaOne (fStep M a b) := by
  unfold fStep
  repeat' apply existsVar
  refine .conj (.conj (unpack ..) (unpack ..)) (.disj (.conj (.eq ..) (.eq ..)) ?_)
  apply disjunction
  intro p hp
  obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hp
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
  refine .conj (.conj (.conj (.eq ..) (.eq ..)) (.eq ..)) ?_
  split <;> repeat' first | apply conj | apply disj | apply eq

theorem haltingHistoryAt_isSigmaOne {N : ℕ} [NeZero N] (M : TM N) :
    IsSigmaOne (haltingHistoryAt M) := by
  unfold haltingHistoryAt
  refine .existsVar (.existsVar (.conj (.conj ?_ (.boundedAll (bvarA 0) ?_)) ?_))
  all_goals
    repeat' first
      | apply step
      | apply unpack
      | apply IsSigmaOne.beta
      | apply IsSigmaOne.existsVar
      | apply IsSigmaOne.conj
      | apply IsSigmaOne.eq

theorem sigma1Halts_isSigmaOne {N : ℕ} [NeZero N] (M : TM N) : IsSigmaOne (sigma1Halts M) :=
  .existsVar (haltingHistoryAt_isSigmaOne M)

theorem haltsWithin_isSigmaOne {N : ℕ} [NeZero N] (M : TM N) (b : Nat) :
    IsSigmaOne (haltsWithin M b) :=
  .existsVar (.conj (.existsVar (.eq ..)) (haltingHistoryAt_isSigmaOne M))

end OpenTuring.Arithmetic.Model.BinaryHistory
