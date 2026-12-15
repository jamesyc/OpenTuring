module
public import OpenTuring.SetTheory.Supported.SelectorContext
public import OpenTuring.SetTheory.Supported.TypedRelationsWitnesses

/-! Assemble uniformly definable set and witness selectors from a typed
formula and a context layout. The caller chooses the slots, parameters,
candidate sort and destination table; no particular signature is required. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.SelectorEntries
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Supported.Tower.TypedRelations

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem setContext_defined {length n : Nat} {sorts : Fin n → Fin (length + 2)}
    (slots : Fin (length + 2) → Nat) (candidate : Fin (length + 1))
    (formula : TypedFormula (Fin.cases candidate.castSucc sorts))
    (parameters : Fin n → V → V) (defined : ∀ i, ℒₛₑₜ-function₁[V] (parameters i)) :
    ℒₛₑₜ-function₁[V] (fun context => formulaObject ladder top (SelectorContext.levels slots context)
      candidate formula (fun i => parameters i context)) := by
  apply formulaObject_uniform_defined
  · intro i
    exact SelectorContext.level_defined (slots i)
  · exact defined

theorem witnessContext_defined {height n : Nat} {sorts : Fin n → Fin height}
    (slots : Fin height → Nat) (candidate : Fin height)
    (formula : TypedFormula (Fin.cases candidate sorts))
    (parameters : Fin n → V → V) (defined : ∀ i, ℒₛₑₜ-function₁[V] (parameters i)) :
    ℒₛₑₜ-function₁[V] (fun context => formulaWitness ladder top (SelectorContext.levels slots context)
      candidate formula (fun i => parameters i context)) :=
  formulaWitness_uniform_defined ladder top candidate formula (fun i => SelectorContext.level (slots i)) parameters
    (fun i => SelectorContext.level_defined (slots i)) defined

theorem first_defined : ∀ i : Fin 1,
    ℒₛₑₜ-function₁[V] (![SelectorContext.first] i) := by
  intro i
  rw [Fin.fin_one_eq_zero i]
  exact SelectorContext.first_defined

theorem both_defined : ∀ i : Fin 2,
    ℒₛₑₜ-function₁[V] (![SelectorContext.first,SelectorContext.second] i) := by
  refine Fin.cases SelectorContext.first_defined ?_
  intro i
  rw [Fin.fin_one_eq_zero i]
  exact SelectorContext.second_defined

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem noParameters_defined : ∀ i : Fin 0,
    ℒₛₑₜ-function₁[V] ((![] : Fin 0 → V → V) i) := fun i => Fin.elim0 i

noncomputable def setEntry {length n : Nat} {sorts : Fin n → Fin (length + 2)}
    (slots : Fin (length + 2) → Nat) (candidate : Fin (length + 1))
    (formula : TypedFormula (Fin.cases candidate.castSucc sorts))
    (parameters : Fin n → V → V) (defined : ∀ i, ℒₛₑₜ-function₁[V] (parameters i)) :
    {f : V → V // ℒₛₑₜ-function₁[V] f} :=
  ⟨_,setContext_defined ladder top slots candidate formula parameters defined⟩

noncomputable def witnessEntry {height n : Nat} {sorts : Fin n → Fin height}
    (slots : Fin height → Nat) (candidate : Fin height)
    (formula : TypedFormula (Fin.cases candidate sorts))
    (parameters : Fin n → V → V) (defined : ∀ i, ℒₛₑₜ-function₁[V] (parameters i)) :
    {f : V → V // ℒₛₑₜ-function₁[V] f} :=
  ⟨_,witnessContext_defined ladder top slots candidate formula parameters defined⟩

end OpenTuring.SetTheory.Supported.SelectorEntries
