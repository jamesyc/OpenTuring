module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreSelectors
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianSelectors
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluation
public import OpenTuring.SetTheory.Recursion.FiniteSelectors
import Mathlib.Tactic.FinCases

/-! The concrete supported-tower algebra for all thirty-two symbols.
The pure membership and optional Cantorian selector families are combined
only here. Numerical dispatch and internal evaluation are supplied by the
generic recursion library. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedAlgebra
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

noncomputable def operation (tag : Fin 32) : V → V → V → V :=
  if small : tag.val < 22 then CoreSelectors.select ladder top ⟨tag.val,small⟩
  else CantorianSelectors.select ladder top ⟨tag.val-22,by omega⟩

theorem operation_defined (tag : Fin 32) : ℒₛₑₜ-function₃[V] (operation ladder top tag) := by
  unfold operation
  split
  · exact CoreSelectors.select_defined ladder top _
  · exact CantorianSelectors.select_defined ladder top _

theorem operation_core (tag : Fin 22) :
    operation ladder top ⟨tag.val,by omega⟩ = CoreSelectors.select ladder top tag := by
  simp only [operation,tag.isLt,dite_true]

theorem operation_cantorian (tag : Fin 10) :
    operation ladder top ⟨tag.val+22,by omega⟩ = CantorianSelectors.select ladder top tag := by
  have notSmall : ¬tag.val+22 < 22 := by omega
  simp only [operation,notSmall,dite_false,Nat.add_sub_cancel]

noncomputable def operations (tag : Fin 32) (inputs : Fin 3 → V) : V :=
  operation ladder top tag (inputs 0) (inputs 1) (inputs 2)

noncomputable def fallback (inputs : Fin 3 → V) : V :=
  TypedRelations.typeDefault ladder top (value (inputs 0) ((5 : Nat) : V))

theorem fallback_defined : Language.DefinableFunction ℒₛₑₜ (fallback ladder top) :=
  Language.DefinableFunction₁.comp (hF := TypedRelations.typeDefault_defined ladder top) (by definability)

noncomputable def select (symbol neighborhood first second : V) : V :=
  FiniteSelectors.dispatch (operations ladder top) (fallback ladder top) symbol ![neighborhood,first,second]

theorem select_defined : ℒₛₑₜ-function₄[V] (select ladder top) := by
  have defined := FiniteSelectors.dispatch_defined (operations ladder top) (operation_defined ladder top)
    (fallback ladder top) (fallback_defined ladder top)
  exact defined.of_iff fun inputs => by
    change inputs 0 = FiniteSelectors.dispatch (operations ladder top) (fallback ladder top)
      (inputs 1) ![inputs 2,inputs 3,inputs 4] ↔ _
    have tail : ![inputs 2,inputs 3,inputs 4] = fun i : Fin 3 => inputs i.succ.succ := by
      funext i
      fin_cases i <;> rfl
    rw [tail]
    rfl

theorem select_symbol (tag : Fin 32) (neighborhood first second : V) :
    select ladder top (tag.val : V) neighborhood first second = operation ladder top tag neighborhood first second :=
  FiniteSelectors.dispatch_value (operations ladder top) (fallback ladder top) tag ![neighborhood,first,second]

noncomputable def algebra : LocalEvaluation.LocalAlgebra V where
  default := TypedRelations.typeDefault ladder top
  select := select ladder top
  default_defined := TypedRelations.typeDefault_defined ladder top
  select_defined := select_defined ladder top

theorem select_mem (tag : Fin 32) {neighborhood : V}
    (bounded : value neighborhood ((5 : Nat) : V) ∈ succ (top : V))
    (proper : value neighborhood ((5 : Nat) : V) ≠ 0) (first second : V) :
    (algebra ladder top).select (tag.val : V) neighborhood first second ∈
      value (types ladder top) (value neighborhood ((5 : Nat) : V)) := by
  change select ladder top (tag.val : V) neighborhood first second ∈ _
  rw [select_symbol]
  unfold operation
  split
  · exact CoreSelectors.select_mem ladder top _ bounded proper first second
  · exact CantorianSelectors.select_mem ladder top _ bounded proper first second

theorem default_value (level : V) :
    (algebra ladder top).default level = TypedRelations.typeDefault ladder top level := rfl

attribute [local irreducible] algebra

theorem neighborhood_center {placement position : V} (natural : position ∈ (ω : V))
    (inside : position ∈ lh placement) :
    value (Neighborhoods.graph InternalEvaluation.neighborhood placement position) ((5 : Nat) : V) =
      znth placement position := by
  have zeroShift : NaturalOffsets.shift 0 position = position := by
    have lifted := Omega.project_value_of_mem natural
    conv_lhs => rw [← lifted]
    rw [NaturalOffsets.shift_value 0 (projectOmega position) (by simp [NaturalOffsets.permitted])]
    simpa [NaturalOffsets.move] using lifted
  have get : InternalEvaluation.neighborhood.get (⟨5,by decide⟩ : Fin InternalEvaluation.neighborhood.length) = (0 : Int) := by decide
  simpa only [get,zeroShift] using
    Neighborhoods.graph_value InternalEvaluation.neighborhood placement position ⟨5,by decide⟩
      (by simpa only [get,zeroShift] using inside)

noncomputable def eval (placement code position : V) : V :=
  InternalEvaluation.eval (algebra ladder top) placement code position

theorem eval_defined : ℒₛₑₜ-function₃[V] (eval ladder top) := InternalEvaluation.eval_defined (algebra ladder top)

theorem eval_mem {placement : V} (finite : lh placement ∈ (ω : V))
    (bounded : ∀ position ∈ lh placement, znth placement position ∈ succ (top : V))
    (proper : ∀ position ∈ lh placement, znth placement position ≠ 0)
    (code : N) {position : V} (inside : position ∈ lh placement) :
    eval ladder top placement code.val position ∈ value (types ladder top) (znth placement position) := by
  have defaults (p : V) (pIn : p ∈ lh placement) :
      (algebra ladder top).default (znth placement p) ∈ value (types ladder top) (znth placement p) := by
    rw [default_value]
    exact TypedRelations.typeDefault_mem ladder top (bounded p pIn) (proper p pIn)
  have selections (tag : Fin 32) (p : V) (pIn : p ∈ lh placement) (first second : V) :
      (algebra ladder top).select (tag.val : V) (Neighborhoods.graph InternalEvaluation.neighborhood placement p) first second ∈
        value (types ladder top) (znth placement p) := by
    have center := neighborhood_center (IsTransitive.ω.transitive _ finite _ pIn) pIn
    have selected := select_mem ladder top tag
      (neighborhood := Neighborhoods.graph InternalEvaluation.neighborhood placement p)
      (by rw [center]; exact bounded p pIn) (by rw [center]; exact proper p pIn) first second
    rw [center] at selected
    exact selected
  exact InternalEvaluation.eval_mem (algebra ladder top) (fun level => value (types ladder top) level)
    (by definability) placement defaults (fun tag p pIn _ _ first second _ _ => selections tag p pIn first second) code inside

def membership (lower _upper first second : V) : Prop :=
  first ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second lower

theorem membership_defined : ℒₛₑₜ-relation₄[V] (membership ladder top) :=
  Language.DefinableRel.comp (P := fun x y : V => x ∈ y) (hP := by definability)
    (Language.DefinableFunction.projection 2)
    (Language.DefinableFunction₂.comp
      (hF := objectExtension_uniform_defined (pool ladder top) (books ladder top) (decoders ladder top))
      (Language.DefinableFunction.projection 3) (Language.DefinableFunction.projection 0))

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedAlgebra
