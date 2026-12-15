module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedAlgebra
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluationWindows
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreTypedClauses
public import OpenTuring.SetTheory.Recursion.NaturalOffsetReadbacks
import Mathlib.Tactic.FinCases

/-! Geometric readback on six consecutive proper tower stages. The base,
placement length, and evaluated term codes are arbitrary internal natural
numbers. All hypotheses concern the actual represented placement. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Recursion
open OpenTuring.SetTheory.Supported.Tower.TypedRelations
open OpenTuring.OmegaInterpretation (arithmeticTranslation lt_iff_mem)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

noncomputable def position (base : N) (index : Nat) : N := base+(index : N)
noncomputable def level (placement : V) (base : N) (index : Nat) : V :=
  znth placement (position base index).val
noncomputable def levels (placement : V) (base : N) : Fin 6 → V := fun i => level placement base i.val

structure Window (placement : V) (base : N) : Prop where
  finite : lh placement ∈ (ω : V)
  space : 5 ≤ base
  endpoint : (position base 8).val ∈ lh placement
  bounded : ∀ p ∈ lh placement, znth placement p ∈ succ (top : V)
  proper : ∀ p ∈ lh placement, znth placement p ≠ 0
  increasing : ∀ i : Fin 5, level placement base i.val ∈ level placement base (i.val+1)

variable {placement : V} {base : arithmeticTranslation.Model V}

theorem Window.inside {top : Ordinal V} (window : Window top placement base) (index : Nat) (bound : index ≤ 8) :
    (position base index).val ∈ lh placement := by
  have below : position base index ≤ position base 8 :=
    NaturalWindows.add_on_left (Nat.cast_le.mpr bound) base
  rcases lt_or_eq_of_le below with strict | same
  · exact (IsOrdinal.nat window.finite).toIsTransitive.transitive _ window.endpoint _ ((lt_iff_mem _ _).mp strict)
  · exact same.symm ▸ window.endpoint

theorem Window.slice {top : Ordinal V} (window : Window top placement base) : ProperSlice top (levels placement base) where
  bounded i := window.bounded _ (window.inside i.val (by omega))
  proper i := window.proper _ (window.inside i.val (by omega))
  increases i := window.increasing i

noncomputable def evalAt (placement : V) (base : N) (code : N) (index : Nat) : V :=
  SupportedAlgebra.eval ladder top placement code.val (position base index).val

theorem Window.eval_typed {ladder : ClosedLadder order} {top : Ordinal V} (window : Window top placement base) (code : N) (index : Fin 6) :
    evalAt ladder top placement base code index.val ∈ value (types ladder top) (levels placement base index) :=
  SupportedAlgebra.eval_mem ladder top window.finite window.bounded window.proper code
    (window.inside index.val (by omega))

noncomputable def neighborhoodAt (placement : V) (base : N) (index : Nat) : V :=
  Neighborhoods.graph InternalEvaluation.neighborhood placement (position base index).val

theorem Window.neighborhood {top : Ordinal V} (window : Window top placement base)
    (index target : Fin 6) (slot : Fin 9) (aligned : index.val+slot.val = target.val+5) :
    value (neighborhoodAt placement base index.val) (slot.val : V) = levels placement base target := by
  have offset : InternalEvaluation.neighborhood.get slot = (slot.val : Int)-5 :=
    by fin_cases slot <;> rfl
  have equation : index.val + (InternalEvaluation.neighborhood.get slot).toNat =
      target.val + (-(InternalEvaluation.neighborhood.get slot)).toNat := by
    rw [offset]
    omega
  have available : (-(InternalEvaluation.neighborhood.get slot)).toNat ≤ index.val := by
    rw [offset]
    omega
  have shifted := NaturalOffsets.shift_fixed base index.val target.val
    (InternalEvaluation.neighborhood.get slot) equation available
  have present : NaturalOffsets.shift (InternalEvaluation.neighborhood.get slot) (position base index.val).val ∈ lh placement := by
    rw [show position base index.val = base+(index.val : N) from rfl,shifted]
    exact window.inside target.val (by omega)
  simpa only [neighborhoodAt,position,levels,level,shifted] using
    Neighborhoods.graph_value InternalEvaluation.neighborhood placement (position base index.val).val slot present

noncomputable def contextAt (placement : V) (base : N) (index : Nat) (first second : V) : V :=
  SelectorContext.pack (neighborhoodAt placement base index) first second

theorem Window.context_level {top : Ordinal V} (window : Window top placement base)
    (index target : Fin 6) (slot : Fin 9) (aligned : index.val+slot.val = target.val+5) (first second : V) :
    SelectorContext.level slot.val (contextAt placement base index.val first second) = levels placement base target := by
  rw [contextAt,SelectorContext.level_pack]
  exact window.neighborhood index target slot aligned

theorem Window.context_levels {top : Ordinal V} (window : Window top placement base) {height : Nat}
    (index : Fin 6) (slots : Fin height → Nat) (targets : Fin height → Fin 6)
    (slotBound : ∀ i, slots i < 9) (aligned : ∀ i, index.val+slots i = (targets i).val+5) (first second : V) :
    SelectorContext.levels slots (contextAt placement base index.val first second) =
      fun i => levels placement base (targets i) := by
  funext i
  exact window.context_level index (targets i) ⟨slots i,slotBound i⟩ (aligned i) first second

theorem Window.eval_operation {ladder : ClosedLadder order} {top : Ordinal V} (window : Window top placement base) (tag : Fin 32)
    (first second : N) (index : Fin 6) :
    evalAt ladder top placement base (Numerical.binaryValue tag first second) index.val =
      SupportedAlgebra.operation ladder top tag (neighborhoodAt placement base index.val)
        (SupportedAlgebra.eval ladder top placement first.val
          (NaturalOffsets.shift (InternalEvaluation.firstOffsets tag) (position base index.val).val))
        (SupportedAlgebra.eval ladder top placement second.val
          (NaturalOffsets.shift (InternalEvaluation.secondOffsets tag) (position base index.val).val)) := by
  have room : (3 : N) ≤ position base index.val :=
    (show (3 : N) ≤ 5 from by norm_num).trans (window.space.trans (by simp [position]))
  have endpoint : ((position base index.val)+3).val ∈ lh placement := by
    have same : position base (index.val+3) = position base index.val + 3 := by
      simp [position,Nat.cast_add,add_assoc]
    rw [←same]
    exact window.inside (index.val+3) (by omega)
  have readback := InternalEvaluation.eval_binary_in_window (SupportedAlgebra.algebra ladder top)
    placement tag first second (position base index.val) window.finite room endpoint
  change evalAt ladder top placement base (Numerical.binaryValue tag first second) index.val =
    SupportedAlgebra.select ladder top (tag.val : V) (neighborhoodAt placement base index.val) _ _ at readback
  rw [SupportedAlgebra.select_symbol ladder top tag] at readback
  exact readback

theorem Window.eval_binary {ladder : ClosedLadder order} {top : Ordinal V} (window : Window top placement base) (tag : Fin 22)
    (first second : N) (index : Fin 6) :
    evalAt ladder top placement base (Numerical.binaryValue ⟨tag.val,by omega⟩ first second) index.val =
      CoreSelectors.select ladder top tag (neighborhoodAt placement base index.val)
        (SupportedAlgebra.eval ladder top placement first.val
          (NaturalOffsets.shift (InternalEvaluation.firstOffsets ⟨tag.val,by omega⟩) (position base index.val).val))
        (SupportedAlgebra.eval ladder top placement second.val
          (NaturalOffsets.shift (InternalEvaluation.secondOffsets ⟨tag.val,by omega⟩) (position base index.val).val)) := by
  rw [window.eval_operation ⟨tag.val,by omega⟩ first second index,SupportedAlgebra.operation_core]

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
