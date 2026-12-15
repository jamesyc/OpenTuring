module
public import OpenTuring.FirstOrder.FiniteTheoryContext
public import OpenTuring.FirstOrder.InternalHerbrand.Expansion
public import OpenTuring.FirstOrder.InternalHerbrand.Quotation

/-! Reading the negative context of a finite universal theory requires
only IΣ₁. Arity may vary by clause; no normalization or witness extraction
is involved. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalHerbrand
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.FiniteTheoryCoding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem negativeContext_prefix {α : Type*} {arity : α → Nat} (clauses : List α)
    (body : (c : α) → Semisentence L (arity c)) (shape : ∀ c, (body c).Open) :
    PrefixSequent L (negativeContext (clauses.map fun c => ∀¹* body c) : V) := by
  intro p member
  obtain ⟨q, mem, rfl⟩ := (mem_negativeContext _ p).mp member
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp mem
  exact prefix_quote_neg_allClosure (body c) (shape c)

end OpenTuring.FirstOrder.InternalHerbrand
