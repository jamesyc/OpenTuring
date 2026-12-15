module
public import OpenTuring.FirstOrder.FiniteTheoryContext
public import OpenTuring.FirstOrder.InternalHerbrand.Expansion
public import OpenTuring.FirstOrder.InternalHerbrand.FourWitnesses
public import OpenTuring.FirstOrder.InternalHerbrand.Quotation

/-! Reading four-slot certificates needs only IΣ₁. Producing an expansion
from a refutation is a separate normalization step. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalHerbrand
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.FiniteTheoryCoding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem four_arguments (p : Semisentence L 4) (shape : p.Open) {q : V}
    (h : Instance L (neg L (⌜∀¹* p⌝ : V)) q) :
    ∃ arguments : Fin 4 → Bootstrapping.Term V L,
      q = ((⌜∼p⌝ : Bootstrapping.Semiformula V L 4).subst arguments).val := by
  apply four_witnesses (⌜∼p⌝ : Bootstrapping.Semiformula V L 4)
  · exact (quantifierFree_quote (∼p)).mpr (by simpa using shape)
  · rw [←quote_neg] at h
    simpa [allClosure_succ,FFL.FirstOrder.Semiformula.neg_allClosure,
      exsClosure_succ,Sentence.quote_eq] using h

/-- Recover both the original clause and its arguments, retaining list membership. -/
theorem expansion_four_arguments {α : Type*} (clauses : List α)
    (body : α → Semisentence L 4) (shape : ∀ c, (body c).Open) {result : V}
    (expansion : Expansion L (negativeContext (clauses.map fun c => ∀¹* body c)) result) :
    ∀ q ∈ result, ∃ c ∈ clauses, ∃ arguments : Fin 4 → Bootstrapping.Term V L,
      q = ((⌜∼body c⌝ : Bootstrapping.Semiformula V L 4).subst arguments).val := by
  intro q member
  obtain ⟨source,sourceMem,certificate⟩ := expansion q member
  obtain ⟨sentence,sentenceMem,rfl⟩ := (mem_negativeContext _ source).mp sourceMem
  obtain ⟨clause,clauseMem,rfl⟩ := List.mem_map.mp sentenceMem
  exact ⟨clause,clauseMem,four_arguments (body clause) (shape clause) certificate⟩

end OpenTuring.FirstOrder.InternalHerbrand
