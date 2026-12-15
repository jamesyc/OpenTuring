module
public import OpenTuring.SetTheory.Recursion.NaturalOffsets
public import OpenTuring.SetTheory.Recursion.DefinableConditionals
public import OpenTuring.SetTheory.Omega.NaturalBounds

/-! A fixed finite vocabulary of signed displacements is interpreted on
arbitrary internal positions. Only the vocabulary is an external list; the
input symbol and every position are actual host objects. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.OffsetTables
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NaturalOffsets

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def lookupFrom : List Int → Nat → V → V → V
  | [], _, _, _ => ω
  | offset :: rest, start, symbol, position =>
    open Classical in
    if symbol = (start : V) then shift offset position else lookupFrom rest (start+1) symbol position

theorem lookupFrom_defined (offsets : List Int) (start : Nat) :
    ℒₛₑₜ-function₂[V] (lookupFrom offsets start) := by
  classical
  induction offsets generalizing start with
  | nil => exact Language.DefinableFunction.const (ω : V)
  | cons offset rest induction =>
    change Language.DefinableFunction ℒₛₑₜ (fun inputs : Fin 2 → V =>
      if inputs 0 = (start : V) then shift offset (inputs 1) else lookupFrom rest (start+1) (inputs 0) (inputs 1))
    apply conditional_defined
    · definability
    · exact Language.DefinableFunction₁.comp (hF := shift_defined offset)
        (Language.DefinableFunction.projection 1)
    · exact induction (start+1)

theorem lookupFrom_value (offsets : List Int) (start : Nat) (index : Fin offsets.length) (position : V) :
    lookupFrom offsets start ((start+index.val : Nat) : V) position = shift (offsets.get index) position := by
  classical
  induction offsets generalizing start with
  | nil => exact Fin.elim0 index
  | cons offset rest induction =>
    cases index using Fin.cases with
    | zero => simp only [Fin.val_zero,Nat.add_zero,lookupFrom,ite_true,List.get_cons_zero]
    | succ index =>
      have unequal : ((start+(index.val+1) : Nat) : V) ≠ (start : V) := by
        intro same
        have equality := OpenTuring.OmegaInterpretation.ofNat_injective same
        omega
      have indexEquation : start+(index.val+1) = (start+1)+index.val := by omega
      change (if ((start+(index.val+1) : Nat) : V) = (start : V) then shift offset position
        else lookupFrom rest (start+1) ((start+(index.val+1) : Nat) : V) position) = _
      rw [ite_eq_right unequal,indexEquation]
      exact induction (start+1) index

noncomputable def lookup (offsets : List Int) (symbol position : V) : V :=
  lookupFrom offsets 0 symbol position

theorem lookup_defined (offsets : List Int) : ℒₛₑₜ-function₂[V] (lookup offsets) :=
  lookupFrom_defined offsets 0

theorem lookup_value (offsets : List Int) (index : Fin offsets.length) (position : V) :
    lookup offsets (index.val : V) position = shift (offsets.get index) position := by
  simpa only [Nat.zero_add,lookup] using lookupFrom_value offsets 0 index position

noncomputable def finiteLookup {count : Nat} (table : Fin count → Int) (symbol position : V) : V :=
  lookup (List.ofFn table) symbol position

theorem finiteLookup_defined {count : Nat} (table : Fin count → Int) :
    ℒₛₑₜ-function₂[V] (finiteLookup table) := lookup_defined (List.ofFn table)

theorem finiteLookup_value {count : Nat} (table : Fin count → Int) (index : Fin count) (position : V) :
    finiteLookup table (index.val : V) position = shift (table index) position := by
  simpa [finiteLookup,List.get_eq_getElem] using
    lookup_value (List.ofFn table) ⟨index.val,by simp⟩ position

end OpenTuring.SetTheory.Recursion.OffsetTables
