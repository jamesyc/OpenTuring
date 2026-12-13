module
public import I3_276.Calibration.StructuredLayout
public import I3_276.Search.OuterOutput
@[expose] public section

open OpenTuring

open OpenTuring.Encoding.Words

namespace I3_276.Lexical

open OpenTuring.Compiler
open OpenTuring.Equational
open Search (reg)
namespace Lowers

theorem placementRules : Search.MacroRules Lowers where
  inc := inc
  clear := clear
  single := single
  cons := cons
  empty := nil
  loop := loop
  ifZeroElseDecrement := ifZeroElseDecrement
  decrementIfPositive := decrementIfPositive

theorem capture (i : Fin 4) : Lowers (Search.capture i) (ModelSearch.scan i) := by
  have base : Lowers (.loop Search.goal true (Search.scanBody i)) _ := post (placementRules.scanBody i)
  have cases₄ : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
  intro c start stop placement
  rcases cases₄ i with rfl | rfl | rfl | rfl
  · exact cons (clear Search.goal) (cons (clear Search.tmp) (cons (placementRules.copy Search.dc Search.tmp)
      (pair (placementRules.dictionaryPart false) (fun h => base h)))) placement
  · exact cons (clear Search.goal) (cons (clear Search.tmp) (cons (placementRules.copy Search.dc Search.tmp)
      (cons (placementRules.dictionaryPart true) (pair (placementRules.dictionaryPart false) (fun h => base h))))) placement
  · exact base placement
  · exact cons (clear Search.goal) (cons (clear Search.tmp) (pair (placementRules.copy Search.dc Search.tmp) (fun h => base h))) placement

theorem emit (i : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Instruction) :
    Lowers (Search.emit i) (ModelSearch.instruction i) := by
  cases i with
  | capture i => exact capture i
  | literal t => exact placementRules.literal t
  | reverse => exact placementRules.exchange

/-- Every row tree lowers compositionally, independently of its size, shape, or tokens. -/
theorem tree (t : Search.RowPaths.Tree) : Lowers t.code (ModelSearch.code t) := by
  induction t with
  | done => exact nil
  | token i t ih => exact pair (emit i) ih
  | read t ih => exact pair (placementRules.read Search.goal) ih
  | test b _ _ ih it =>
    cases b <;> exact branch ih it

end Lowers
end I3_276.Lexical
