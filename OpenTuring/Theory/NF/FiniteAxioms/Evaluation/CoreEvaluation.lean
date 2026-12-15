module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
import Mathlib.Tactic.FinCases

/-! Exact evaluation of the concrete pure-membership selectors inside a
proper placement window. The arbitrary child values are internal term
codes, so these equations also cover nonstandard numerical assignments. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Recursion
open OpenTuring.SetTheory.Supported.Tower.TypedOperations
open OpenTuring.SetTheory.Supported.Tower.TypedRelations
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem Window.eval_binary_at (window : Window top placement base) (tag : Fin 22)
    (first second : N) (index firstIndex secondIndex : Fin 6)
    (firstShift : (firstIndex.val : Int) = (index.val : Int)+InternalEvaluation.firstOffsets ⟨tag.val,by omega⟩)
    (secondShift : (secondIndex.val : Int) = (index.val : Int)+InternalEvaluation.secondOffsets ⟨tag.val,by omega⟩) :
    evalAt ladder top placement base (Numerical.binaryValue ⟨tag.val,by omega⟩ first second) index.val =
      CoreSelectors.select ladder top tag (neighborhoodAt placement base index.val)
        (evalAt ladder top placement base first firstIndex.val) (evalAt ladder top placement base second secondIndex.val) := by
  rw [window.eval_binary tag first second index]
  rw [show (position base index.val).val = (base+(index.val : N)).val from rfl,
    NaturalOffsets.shift_fixed_of_int base index.val firstIndex.val _ firstShift,
    NaturalOffsets.shift_fixed_of_int base index.val secondIndex.val _ secondShift]
  rfl

theorem Window.eval_raw_at (window : Window top placement base) (tag : Fin 22) (nonzero : tag ≠ 0)
    (first second : N) (index firstIndex secondIndex : Fin 6)
    (firstShift : (firstIndex.val : Int) = (index.val : Int)+InternalEvaluation.firstOffsets ⟨tag.val,by omega⟩)
    (secondShift : (secondIndex.val : Int) = (index.val : Int)+InternalEvaluation.secondOffsets ⟨tag.val,by omega⟩) :
    evalAt ladder top placement base (Numerical.binaryValue ⟨tag.val,by omega⟩ first second) index.val =
      CoreSelectors.raw ladder top tag (contextAt placement base index.val
        (evalAt ladder top placement base first firstIndex.val) (evalAt ladder top placement base second secondIndex.val)) := by
  rw [window.eval_binary_at tag first second index firstIndex secondIndex firstShift secondShift]
  have center : SelectorContext.level 5 (contextAt placement base index.val
      (evalAt ladder top placement base first firstIndex.val) (evalAt ladder top placement base second secondIndex.val)) =
      levels placement base index := window.context_level index index 5 rfl _ _
  apply CoreSelectors.guarded_nonzero ladder top tag nonzero
  · exact center.symm ▸ window.slice.bounded index
  · exact center.symm ▸ window.slice.proper index

theorem Window.context_prefix (window : Window top placement base) {length : Nat}
    (bound : length ≤ 4) (index : Fin 6) (slots : Fin (length+2) → Nat)
    (slotBound : ∀ i, slots i < 9) (aligned : ∀ i, index.val+slots i = i.val+5) (first second : V) :
    SelectorContext.levels slots (contextAt placement base index.val first second) =
      prefixLevels (levels placement base) bound :=
  window.context_levels index slots (fun i => i.castLE (Nat.add_le_add_right bound 2)) slotBound aligned first second

theorem Window.eval_singleton (window : Window top placement base) (first second : N) (index : Fin 5) :
    evalAt ladder top placement base (Numerical.binaryValue 0 first second) (index.val+1) =
      singletonObject (level placement base index.val) (evalAt ladder top placement base first index.val) := by
  have readback := window.eval_binary_at (ladder := ladder) 0 first second index.succ index.castSucc index.succ
    (by change (index.val : Int) = (index.val+1 : Nat)+(-1); omega)
    (by change ((index.val+1 : Nat) : Int) = (index.val+1 : Nat)+0; omega)
  change evalAt ladder top placement base (Numerical.binaryValue 0 first second) (index.val+1) =
    CoreSelectors.guarded ladder top 0 (contextAt placement base (index.val+1)
      (evalAt ladder top placement base first index.val) (evalAt ladder top placement base second (index.val+1))) at readback
  rw [readback]
  have low : SelectorContext.level 4 (contextAt placement base (index.val+1)
      (evalAt ladder top placement base first index.val) (evalAt ladder top placement base second (index.val+1))) =
      level placement base index.val := window.context_level index.succ index.castSucc 4 (by simp) _ _
  have high : SelectorContext.level 5 (contextAt placement base (index.val+1)
      (evalAt ladder top placement base first index.val) (evalAt ladder top placement base second (index.val+1))) =
      level placement base (index.val+1) := window.context_level index.succ index.succ 5 rfl _ _
  have slice : ProperSlice top (SelectorContext.levels ![4,5]
      (contextAt placement base (index.val+1) (evalAt ladder top placement base first index.val)
        (evalAt ladder top placement base second (index.val+1)))) := by
    have same : SelectorContext.levels ![4,5]
        (contextAt placement base (index.val+1) (evalAt ladder top placement base first index.val)
          (evalAt ladder top placement base second (index.val+1))) =
          ![level placement base index.val,level placement base (index.val+1)] := by
      funext i
      fin_cases i
      · exact low
      · exact high
    rw [same]
    constructor
    · intro i; fin_cases i
      · exact window.slice.bounded index.castSucc
      · exact window.slice.bounded index.succ
    · intro i; fin_cases i
      · exact window.slice.proper index.castSucc
      · exact window.slice.proper index.succ
    · intro i; rw [Fin.fin_one_eq_zero i]
      exact window.increasing index
  have typed : SelectorContext.first (contextAt placement base (index.val+1)
      (evalAt ladder top placement base first index.val) (evalAt ladder top placement base second (index.val+1))) ∈
      value (types ladder top) (SelectorContext.level 4 (contextAt placement base (index.val+1)
        (evalAt ladder top placement base first index.val) (evalAt ladder top placement base second (index.val+1)))) := by
    rw [low]
    have inside : evalAt ladder top placement base first index.val ∈ value (types ladder top) (level placement base index.val) :=
      window.eval_typed (ladder := ladder) first index.castSucc
    simpa only [contextAt,SelectorContext.first_pack] using inside
  rw [CoreSelectors.guarded_singleton ladder top slice typed,low]
  simp only [contextAt,SelectorContext.first_pack]

theorem Window.eval_unordered (window : Window top placement base) (first second : N) (index : Fin 5) :
    evalAt ladder top placement base (Numerical.binaryValue 1 first second) (index.val+1) =
      unorderedObject ladder top (level placement base index.val) (level placement base (index.val+1))
        (evalAt ladder top placement base first index.val) (evalAt ladder top placement base second index.val) := by
  have readback := window.eval_raw_at (ladder := ladder) 1 (by decide) first second index.succ index.castSucc index.castSucc
    (by change (index.val : Int) = (index.val+1 : Nat)+(-1); omega)
    (by change (index.val : Int) = (index.val+1 : Nat)+(-1); omega)
  change evalAt ladder top placement base (Numerical.binaryValue 1 first second) (index.val+1) =
    CoreSelectors.raw ladder top 1 (contextAt placement base (index.val+1)
      (evalAt ladder top placement base first index.val) (evalAt ladder top placement base second index.val)) at readback
  have low : SelectorContext.level 4 (contextAt placement base (index.val+1)
      (evalAt ladder top placement base first index.val) (evalAt ladder top placement base second index.val)) =
      level placement base index.val := window.context_level index.succ index.castSucc 4 (by simp) _ _
  have high : SelectorContext.level 5 (contextAt placement base (index.val+1)
      (evalAt ladder top placement base first index.val) (evalAt ladder top placement base second index.val)) =
      level placement base (index.val+1) := window.context_level index.succ index.succ 5 rfl _ _
  rw [readback,CoreSelectors.raw_unordered,low,high]
  simp only [contextAt,SelectorContext.first_pack,SelectorContext.second_pack]

theorem Window.eval_pair (window : Window top placement base) (first second : N) (index : Fin 4) :
    evalAt ladder top placement base
      (Numerical.binaryValue 1 (Numerical.binaryValue 0 first 0) (Numerical.binaryValue 1 first second)) (index.val+2) =
      orderedObject ladder top (level placement base index.val) (level placement base (index.val+1))
        (level placement base (index.val+2)) (evalAt ladder top placement base first index.val)
        (evalAt ladder top placement base second index.val) := by
  have outer := window.eval_unordered (ladder := ladder) (Numerical.binaryValue 0 first 0)
    (Numerical.binaryValue 1 first second) (⟨index.val+1,by omega⟩ : Fin 5)
  change evalAt ladder top placement base
      (Numerical.binaryValue 1 (Numerical.binaryValue 0 first 0) (Numerical.binaryValue 1 first second)) (index.val+2) =
    unorderedObject ladder top (level placement base (index.val+1)) (level placement base (index.val+2))
      (evalAt ladder top placement base (Numerical.binaryValue 0 first 0) (index.val+1))
      (evalAt ladder top placement base (Numerical.binaryValue 1 first second) (index.val+1)) at outer
  have single := window.eval_singleton (ladder := ladder) first 0 (⟨index.val,by omega⟩ : Fin 5)
  have unordered := window.eval_unordered (ladder := ladder) first second (⟨index.val,by omega⟩ : Fin 5)
  change evalAt ladder top placement base (Numerical.binaryValue 0 first 0) (index.val+1) = _ at single
  change evalAt ladder top placement base (Numerical.binaryValue 1 first second) (index.val+1) = _ at unordered
  rw [outer,single,unordered]
  rfl

theorem Window.eval_firstProjection (window : Window top placement base) (first second : N) (index : Fin 4) :
    evalAt ladder top placement base (Numerical.binaryValue 13 first second) index.val =
      pairProjection ladder top true (level placement base index.val) (level placement base (index.val+1))
        (level placement base (index.val+2)) (evalAt ladder top placement base first (index.val+2)) := by
  have readback := window.eval_raw_at (ladder := ladder) 13 (by decide) first second
    (⟨index.val,by omega⟩ : Fin 6) (⟨index.val+2,by omega⟩ : Fin 6) (⟨index.val,by omega⟩ : Fin 6)
    (by change ((index.val+2 : Nat) : Int) = (index.val : Int)+2; omega)
    (by change (index.val : Int) = (index.val : Int)+0; omega)
  change evalAt ladder top placement base (Numerical.binaryValue 13 first second) index.val =
    CoreSelectors.raw ladder top 13 (contextAt placement base index.val
      (evalAt ladder top placement base first (index.val+2)) (evalAt ladder top placement base second index.val)) at readback
  have low : SelectorContext.level 5 (contextAt placement base index.val
      (evalAt ladder top placement base first (index.val+2)) (evalAt ladder top placement base second index.val)) =
      level placement base index.val := window.context_level ⟨index.val,by omega⟩ ⟨index.val,by omega⟩ 5 rfl _ _
  have middle : SelectorContext.level 6 (contextAt placement base index.val
      (evalAt ladder top placement base first (index.val+2)) (evalAt ladder top placement base second index.val)) =
      level placement base (index.val+1) := window.context_level ⟨index.val,by omega⟩ ⟨index.val+1,by omega⟩ 6 (by change index.val+6 = index.val+1+5; omega) _ _
  have high : SelectorContext.level 7 (contextAt placement base index.val
      (evalAt ladder top placement base first (index.val+2)) (evalAt ladder top placement base second index.val)) =
      level placement base (index.val+2) := window.context_level ⟨index.val,by omega⟩ ⟨index.val+2,by omega⟩ 7 (by change index.val+7 = index.val+2+5; omega) _ _
  rw [readback,CoreSelectors.raw_firstProjection,low,middle,high]
  simp only [contextAt,SelectorContext.first_pack]

theorem Window.eval_secondProjection (window : Window top placement base) (first second : N) (index : Fin 4) :
    evalAt ladder top placement base (Numerical.binaryValue 14 first second) index.val =
      pairProjection ladder top false (level placement base index.val) (level placement base (index.val+1))
        (level placement base (index.val+2)) (evalAt ladder top placement base first (index.val+2)) := by
  have readback := window.eval_raw_at (ladder := ladder) 14 (by decide) first second
    (⟨index.val,by omega⟩ : Fin 6) (⟨index.val+2,by omega⟩ : Fin 6) (⟨index.val,by omega⟩ : Fin 6)
    (by change ((index.val+2 : Nat) : Int) = (index.val : Int)+2; omega)
    (by change (index.val : Int) = (index.val : Int)+0; omega)
  change evalAt ladder top placement base (Numerical.binaryValue 14 first second) index.val =
    CoreSelectors.raw ladder top 14 (contextAt placement base index.val
      (evalAt ladder top placement base first (index.val+2)) (evalAt ladder top placement base second index.val)) at readback
  have low : SelectorContext.level 5 (contextAt placement base index.val
      (evalAt ladder top placement base first (index.val+2)) (evalAt ladder top placement base second index.val)) =
      level placement base index.val := window.context_level ⟨index.val,by omega⟩ ⟨index.val,by omega⟩ 5 rfl _ _
  have middle : SelectorContext.level 6 (contextAt placement base index.val
      (evalAt ladder top placement base first (index.val+2)) (evalAt ladder top placement base second index.val)) =
      level placement base (index.val+1) := window.context_level ⟨index.val,by omega⟩ ⟨index.val+1,by omega⟩ 6 (by change index.val+6 = index.val+1+5; omega) _ _
  have high : SelectorContext.level 7 (contextAt placement base index.val
      (evalAt ladder top placement base first (index.val+2)) (evalAt ladder top placement base second index.val)) =
      level placement base (index.val+2) := window.context_level ⟨index.val,by omega⟩ ⟨index.val+2,by omega⟩ 7 (by change index.val+7 = index.val+2+5; omega) _ _
  rw [readback,CoreSelectors.raw_secondProjection,low,middle,high]
  simp only [contextAt,SelectorContext.first_pack]

theorem Window.eval_singletonImage (window : Window top placement base) (first second : N) (index : Fin 4) :
    evalAt ladder top placement base (Numerical.binaryValue 18 first second) (index.val+2) =
      singletonImageObject ladder top (fun i : Fin 3 => level placement base (index.val+i.val))
        (evalAt ladder top placement base first (index.val+1)) := by
  have readback := window.eval_raw_at (ladder := ladder) 18 (by decide) first second
    (⟨index.val+2,by omega⟩ : Fin 6) (⟨index.val+1,by omega⟩ : Fin 6) (⟨index.val+2,by omega⟩ : Fin 6)
    (by change ((index.val+1 : Nat) : Int) = (index.val+2 : Nat)+(-1); omega)
    (by change ((index.val+2 : Nat) : Int) = (index.val+2 : Nat)+0; omega)
  change evalAt ladder top placement base (Numerical.binaryValue 18 first second) (index.val+2) =
    CoreSelectors.raw ladder top 18 (contextAt placement base (index.val+2)
      (evalAt ladder top placement base first (index.val+1)) (evalAt ladder top placement base second (index.val+2))) at readback
  have stages : SelectorContext.levels ![3,4,5] (contextAt placement base (index.val+2)
      (evalAt ladder top placement base first (index.val+1)) (evalAt ladder top placement base second (index.val+2))) =
      fun i : Fin 3 => level placement base (index.val+i.val) :=
    window.context_levels ⟨index.val+2,by omega⟩ ![3,4,5] (fun i : Fin 3 => ⟨index.val+i.val,by omega⟩)
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> simp) _ _
  rw [readback,CoreSelectors.raw_singletonImage,stages]
  simp only [contextAt,SelectorContext.first_pack]

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
