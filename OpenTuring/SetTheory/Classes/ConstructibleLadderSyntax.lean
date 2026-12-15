module
public import OpenTuring.SetTheory.Classes.ConstructibleLadder
public import OpenTuring.SetTheory.Order.SuccessorCardinalSyntax

/-! Fixed, model-independent syntax for the already constructed closed
ladder. The ordinal recursion is represented by its actual set-sized
attempts; no satisfaction predicate or ladder-existence premise is added. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion

def ladderHistoryBoundDef : SetTheorySemisentence 2 :=
  f“value history. ∃ omega, !isω omega ∧
    value = !union.dfn (!union.dfn omega (!succ.dfn (!lh.dfn history)))
      (!sUnion.dfn (!range.dfn history))”

def ladderCardinalNextDef : SetTheorySemisentence 2 :=
  f“value history. value = !successorCardinalDef
    (!successorCardinalDef (!ladderHistoryBoundDef history))”

def ladderCardinalBlueprint : RecursionBlueprint 0 := ⟨ladderCardinalNextDef⟩

def ladderCardinalDef : SetTheorySemisentence 2 := ladderCardinalBlueprint.result_dfn

def closedLadderLevelDef : SetTheorySemisentence 2 :=
  “level index. ∃ empty height, !isEmpty empty ∧
    !ladderCardinalDef height index ∧ !relativeConstructibleStageDef level empty height”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ladderHistoryBound_defines :
    DefinedFunction (fun v : Fin 1 → V => ladderHistoryBound (v 0)) ladderHistoryBoundDef :=
  .mk fun v => by
    simp [ladderHistoryBoundDef, ladderHistoryBound, ω.defined.iff,
      union.defined.iff, succ.defined.iff, lh.defined.iff, sUnion.defined.iff, range.defined.iff]

theorem ladderCardinalNext_defines :
    DefinedFunction (fun v : Fin 1 → V => ladderCardinalNext (v 0)) ladderCardinalNextDef :=
  .mk fun v => by
    simp [ladderCardinalNextDef, ladderCardinalNext,
      successorCardinal_defines.iff, ladderHistoryBound_defines.iff]

noncomputable def ladderConstruction : Construction V ladderCardinalBlueprint where
  map _ := ladderCardinalNext
  map_defined := ladderCardinalNext_defines

theorem ladderCardinal_defines :
    DefinedFunction (fun v : Fin 1 → V => ladderCardinal (v 0)) ladderCardinalDef := by
  exact (ladderConstruction (V := V)).result_defined

theorem closedLadderLevel_defines :
    DefinedFunction (fun v : Fin 1 → V => closedLadderLevel (v 0)) closedLadderLevelDef :=
  .mk fun v => by
    simp [closedLadderLevelDef, closedLadderLevel, IsEmpty.defined.iff,
      ladderCardinal_defines.iff, relativeConstructibleStage_defines.iff]

end OpenTuring.SetTheory.Classes
