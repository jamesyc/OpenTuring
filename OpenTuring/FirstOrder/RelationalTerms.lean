module
public import OpenTuring.FirstOrder.RelationalLanguage
@[expose] public section

namespace OpenTuring.RelationalTerms

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

/-- In a relational language, an internally coded term is a bound or free
variable, provided its internal function-symbol predicate is empty. -/
theorem term_cases (noFunc : ∀ k f : V, ¬ L.IsFunc k f) {n t : V} :
    IsSemiterm L n t ↔ (∃ i < n, t = ^#i) ∨ ∃ i, t = ^&i := by
  rw [IsSemiterm.case_iff]
  simp [noFunc]

private theorem closed_eq_fvar (noFunc : ∀ k f : V, ¬ L.IsFunc k f)
    {t : V} (ht : IsSemiterm L 0 t) : ∃ x, t = ^&x := by
  rcases (term_cases noFunc).mp ht with ⟨z, hz, _⟩ | free
  · simp at hz
  · exact free

theorem shift_closed (noFunc : ∀ k f : V, ¬ L.IsFunc k f)
    {t : V} (ht : IsSemiterm L 0 t) : termBShift L t = t := by
  obtain ⟨x, rfl⟩ := closed_eq_fvar noFunc ht
  simp

theorem weaken_closed (noFunc : ∀ k f : V, ¬ L.IsFunc k f)
    {t : V} (ht : IsSemiterm L 0 t) (n : V) : IsSemiterm L n t := by
  obtain ⟨x, rfl⟩ := closed_eq_fvar noFunc ht
  simp

theorem subst_closed (noFunc : ∀ k f : V, ¬ L.IsFunc k f)
    {t w : V} (ht : IsSemiterm L 0 t) : termSubst L w t = t := by
  obtain ⟨x, rfl⟩ := closed_eq_fvar noFunc ht
  simp

end OpenTuring.RelationalTerms
