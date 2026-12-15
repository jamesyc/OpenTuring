module
public import OpenTuring.SetTheory.Recursion.DefinableConditionals
public import OpenTuring.SetTheory.Omega.NaturalBounds

/-! Definable dispatch through a fixed finite vocabulary. The operation
arity is arbitrary. The symbol is a host object, and the matching labels
are the distinct host numerals. This construction does not enumerate any
internally finite set: only the externally fixed signature is a list. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.FiniteSelectors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

noncomputable def dispatchFrom {arity : Nat} (fallback : (Fin arity → V) → V) :
    List ((Fin arity → V) → V) → Nat → V → (Fin arity → V) → V
  | [], _, _, inputs => fallback inputs
  | operation :: rest, start, symbol, inputs =>
    open Classical in
    if symbol = (start : V) then operation inputs else dispatchFrom fallback rest (start+1) symbol inputs

theorem dispatchFrom_defined {arity : Nat} (fallback : (Fin arity → V) → V)
    (fallbackDefined : Language.DefinableFunction ℒₛₑₜ fallback)
    (operations : List ((Fin arity → V) → V))
    (operationsDefined : ∀ operation ∈ operations, Language.DefinableFunction ℒₛₑₜ operation)
    (start : Nat) : Language.DefinableFunction ℒₛₑₜ (fun inputs : Fin (arity+1) → V =>
      dispatchFrom fallback operations start (inputs 0) (fun i => inputs i.succ)) := by
  classical
  induction operations generalizing start with
  | nil =>
    exact Language.DefinableFunction.substitution fallbackDefined
      (fun i => Language.DefinableFunction.projection i.succ)
  | cons operation rest induction =>
    change Language.DefinableFunction ℒₛₑₜ (fun inputs : Fin (arity+1) → V =>
      if inputs 0 = (start : V) then operation (fun i => inputs i.succ)
      else dispatchFrom fallback rest (start+1) (inputs 0) (fun i => inputs i.succ))
    apply conditional_defined (by definability)
    · exact Language.DefinableFunction.substitution
        (operationsDefined operation (List.mem_cons_self ..))
        (fun i => Language.DefinableFunction.projection i.succ)
    · exact induction (fun operation member => operationsDefined operation (List.mem_cons_of_mem _ member)) (start+1)

theorem dispatchFrom_value {arity : Nat} (fallback : (Fin arity → V) → V)
    (operations : List ((Fin arity → V) → V)) (start : Nat)
    (index : Fin operations.length) (inputs : Fin arity → V) :
    dispatchFrom fallback operations start ((start+index.val : Nat) : V) inputs = operations.get index inputs := by
  classical
  induction operations generalizing start with
  | nil => exact Fin.elim0 index
  | cons operation rest induction =>
    cases index using Fin.cases with
    | zero => simp only [Fin.val_zero,Nat.add_zero,dispatchFrom,ite_true,List.get_cons_zero]
    | succ index =>
      have unequal : ((start+(index.val+1) : Nat) : V) ≠ (start : V) := by
        intro same
        have equality := OpenTuring.OmegaInterpretation.ofNat_injective same
        omega
      have indexEquation : start+(index.val+1) = (start+1)+index.val := by omega
      change (if ((start+(index.val+1) : Nat) : V) = (start : V) then operation inputs
        else dispatchFrom fallback rest (start+1) ((start+(index.val+1) : Nat) : V) inputs) = _
      rw [ite_eq_right unequal,indexEquation]
      exact induction (start+1) index

noncomputable def dispatch {arity count : Nat} (operations : Fin count → (Fin arity → V) → V)
    (fallback : (Fin arity → V) → V) (symbol : V) (inputs : Fin arity → V) : V :=
  dispatchFrom fallback (List.ofFn operations) 0 symbol inputs

theorem dispatch_defined {arity count : Nat} (operations : Fin count → (Fin arity → V) → V)
    (operationsDefined : ∀ tag, Language.DefinableFunction ℒₛₑₜ (operations tag))
    (fallback : (Fin arity → V) → V) (fallbackDefined : Language.DefinableFunction ℒₛₑₜ fallback) :
    Language.DefinableFunction ℒₛₑₜ (fun inputs : Fin (arity+1) → V =>
      dispatch operations fallback (inputs 0) (fun i => inputs i.succ)) := by
  apply dispatchFrom_defined fallback fallbackDefined
  intro operation member
  obtain ⟨tag,rfl⟩ := List.mem_ofFn.mp member
  exact operationsDefined tag

theorem dispatch_value {arity count : Nat} (operations : Fin count → (Fin arity → V) → V)
    (fallback : (Fin arity → V) → V) (tag : Fin count) (inputs : Fin arity → V) :
    dispatch operations fallback (tag.val : V) inputs = operations tag inputs := by
  simpa only [dispatch,Nat.zero_add,List.get_eq_getElem,List.getElem_ofFn] using
    dispatchFrom_value fallback (List.ofFn operations) 0 ⟨tag.val,by simp⟩ inputs

end OpenTuring.SetTheory.Recursion.FiniteSelectors
