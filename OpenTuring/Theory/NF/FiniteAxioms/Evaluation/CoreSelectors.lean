module
public import OpenTuring.SetTheory.Supported.TypedRelationsTriples
public import OpenTuring.SetTheory.Supported.TypedRelationsColumnWitness
public import OpenTuring.SetTheory.Supported.TypedPairProjections
public import OpenTuring.SetTheory.Supported.TypedRelationsDefaults
public import OpenTuring.SetTheory.Supported.SelectorEntries

/-! The first twenty-two slots of the common finite vocabulary.
Only slots 0--17 occur in the pure clauses. Slot 18 supplies singleton
image for the optional extension; slots 19--21 are reserved.
All set-forming and witness operations are actual constructions in the
supported tower. The neighborhood uses slots 0--8 for offsets -5 through +3 with
center slot 5. The last three unconstrained symbols use the center default. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreSelectors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Supported.Tower.TypedOperations
open OpenTuring.SetTheory.Supported.Tower.TypedRelations

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

-- Preserve the original qualified names for existing table clients.
export OpenTuring.SetTheory.Supported.SelectorEntries
  (setContext_defined witnessContext_defined first_defined both_defined noParameters_defined
    setEntry witnessEntry)

/-- The functions and their first-order definitions are supplied together.
This is a literal finite table of proved constructors. -/
noncomputable def table : Fin 22 → {f : V → V // ℒₛₑₜ-function₁[V] f} := ![
  ⟨fun c => singletonObject (SelectorContext.level 4 c) (SelectorContext.first c),
    Language.DefinableFunction₂.comp (hF := singletonObject_defined)
      (SelectorContext.level_defined 4) SelectorContext.first_defined⟩,
  ⟨fun c => unorderedObject ladder top (SelectorContext.level 4 c) (SelectorContext.level 5 c)
      (SelectorContext.first c) (SelectorContext.second c),
    Language.DefinableFunction₄.comp (hF := unordered_uniform_defined ladder top)
      (SelectorContext.level_defined 4) (SelectorContext.level_defined 5)
      SelectorContext.first_defined SelectorContext.second_defined⟩,
  ⟨fun c => intersectionObject ladder top (SelectorContext.level 4 c) (SelectorContext.level 5 c)
      (SelectorContext.first c) (SelectorContext.second c),
    Language.DefinableFunction₄.comp (hF := intersection_uniform_defined ladder top)
      (SelectorContext.level_defined 4) (SelectorContext.level_defined 5)
      SelectorContext.first_defined SelectorContext.second_defined⟩,
  ⟨fun c => complementObject ladder top (SelectorContext.level 4 c) (SelectorContext.level 5 c) (SelectorContext.first c),
    Language.DefinableFunction₃.comp (hF := complement_uniform_defined ladder top)
      (SelectorContext.level_defined 4) (SelectorContext.level_defined 5) SelectorContext.first_defined⟩,
  setEntry ladder top ![1,2,3,4,5] 3 singletonLiftFormula ![SelectorContext.first] first_defined,
  setEntry ladder top ![0,1,2,3,4,5] 4 (tripleProjectionFormula true) ![SelectorContext.first] first_defined,
  setEntry ladder top ![0,1,2,3,4,5] 4 (tripleProjectionFormula false) ![SelectorContext.first] first_defined,
  setEntry ladder top ![2,3,4,5] 2 verticalCylinderFormula ![SelectorContext.first] first_defined,
  setEntry ladder top ![4,5,6,7,8] 0 universalColumnFormula ![SelectorContext.first] first_defined,
  setEntry ladder top ![2,3,4,5] 2 converseFormula ![SelectorContext.first] first_defined,
  setEntry ladder top ![3,4,5] 1 singletonClassFormula ![] noParameters_defined,
  setEntry ladder top ![1,2,3,4,5] 3 subsetRelationFormula ![] noParameters_defined,
  witnessEntry ladder top ![5,6] 0 differenceWitnessFormula ![SelectorContext.first,SelectorContext.second] both_defined,
  ⟨fun c => pairProjection ladder top true (SelectorContext.level 5 c) (SelectorContext.level 6 c)
      (SelectorContext.level 7 c) (SelectorContext.first c),
    Language.DefinableFunction₄.comp (hF := pairProjection_defined ladder top true)
      (SelectorContext.level_defined 5) (SelectorContext.level_defined 6) (SelectorContext.level_defined 7)
      SelectorContext.first_defined⟩,
  ⟨fun c => pairProjection ladder top false (SelectorContext.level 5 c) (SelectorContext.level 6 c)
      (SelectorContext.level 7 c) (SelectorContext.first c),
    Language.DefinableFunction₄.comp (hF := pairProjection_defined ladder top false)
      (SelectorContext.level_defined 5) (SelectorContext.level_defined 6) (SelectorContext.level_defined 7)
      SelectorContext.first_defined⟩,
  witnessEntry ladder top ![5,6] 0 singletonPreimageFormula ![SelectorContext.first] first_defined,
  witnessEntry ladder top ![4,5,6,7,8] 1 universalFailureFormula ![SelectorContext.first,SelectorContext.second] both_defined,
  witnessEntry ladder top ![5,6] 0 relativeDifferenceWitnessFormula ![SelectorContext.first,SelectorContext.second] both_defined,
  setEntry ladder top ![3,4,5] 1 singletonImageFormula ![SelectorContext.first] first_defined,
  ⟨fun c => typeDefault ladder top (SelectorContext.level 5 c),
    Language.DefinableFunction₁.comp (hF := typeDefault_defined ladder top) (SelectorContext.level_defined 5)⟩,
  ⟨fun c => typeDefault ladder top (SelectorContext.level 5 c),
    Language.DefinableFunction₁.comp (hF := typeDefault_defined ladder top) (SelectorContext.level_defined 5)⟩,
  ⟨fun c => typeDefault ladder top (SelectorContext.level 5 c),
    Language.DefinableFunction₁.comp (hF := typeDefault_defined ladder top) (SelectorContext.level_defined 5)⟩]

noncomputable def raw (tag : Fin 22) (context : V) : V := (table ladder top tag).val context

theorem raw_defined (tag : Fin 22) : ℒₛₑₜ-function₁[V] (raw ladder top tag) := (table ladder top tag).property

noncomputable def guarded (tag : Fin 22) (context : V) : V :=
  typeGuard ladder top (SelectorContext.level 5 context) (raw ladder top tag context)

theorem guarded_defined (tag : Fin 22) : ℒₛₑₜ-function₁[V] (guarded ladder top tag) := by
  unfold guarded
  exact Language.DefinableFunction₂.comp (hF := typeGuard_defined ladder top)
    (SelectorContext.level_defined 5) (raw_defined ladder top tag)

noncomputable def select (tag : Fin 22) (neighborhood first second : V) : V :=
  guarded ladder top tag (SelectorContext.pack neighborhood first second)

theorem select_defined (tag : Fin 22) : ℒₛₑₜ-function₃[V] (select ladder top tag) := by
  unfold select
  exact Language.DefinableFunction₁.comp (hF := guarded_defined ladder top tag) SelectorContext.pack_defined

theorem guarded_mem (tag : Fin 22) {context : V}
    (bounded : SelectorContext.level 5 context ∈ succ (top : V))
    (proper : SelectorContext.level 5 context ≠ 0) :
    guarded ladder top tag context ∈ value (types ladder top) (SelectorContext.level 5 context) :=
  typeGuard_mem ladder top bounded proper _

theorem select_mem (tag : Fin 22) {neighborhood : V}
    (bounded : value neighborhood ((5 : Nat) : V) ∈ succ (top : V))
    (proper : value neighborhood ((5 : Nat) : V) ≠ 0) (first second : V) :
    select ladder top tag neighborhood first second ∈ value (types ladder top) (value neighborhood ((5 : Nat) : V)) := by
  simpa only [select,SelectorContext.level_pack] using
    guarded_mem ladder top tag (context := SelectorContext.pack neighborhood first second)
    (by simpa only [SelectorContext.level_pack] using bounded)
    (by simpa only [SelectorContext.level_pack] using proper)

theorem guarded_eq_raw (tag : Fin 22) {context : V}
    (inside : raw ladder top tag context ∈ value (types ladder top) (SelectorContext.level 5 context)) :
    guarded ladder top tag context = raw ladder top tag context := typeGuard_of_mem ladder top inside

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreSelectors
