module
public import OpenTuring.SetTheory.Supported.TypedRelationsSyntax
public import OpenTuring.SetTheory.Supported.TypedOperationDefinability

/-! Actual selected objects for fixed typed predicates. The formula may
use parameters at any stage of the finite slice. Uniform definability
allows those stages and parameters to be read from a represented context. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem holds_uniform_defined {height n : Nat} {sorts : Fin n → Fin height}
    (formula : TypedFormula sorts) (pool types books decoders : V)
    {m : Nat} (levels : Fin height → (Fin m → V) → V) (env : Fin n → (Fin m → V) → V)
    (levelsDefined : ∀ i, Language.DefinableFunction ℒₛₑₜ (levels i))
    (envDefined : ∀ i, Language.DefinableFunction ℒₛₑₜ (env i)) :
    Language.Definable ℒₛₑₜ
      (fun v => formula.Holds pool types books decoders (fun i => levels i v) (fun i => env i v)) := by
  induction formula generalizing m with
  | falsity => exact (by definability)
  | equal i j same => exact Language.DefinableRel.comp (envDefined i) (envDefined j)
  | @member n sorts i j next =>
    exact Language.DefinableRel.comp (P := fun x y : V => x ∈ y) (hP := by definability) (envDefined i)
      (Language.DefinableFunction₅.comp (hF := objectExtension_defines.to_definable)
        (Language.DefinableFunction.const pool) (Language.DefinableFunction.const books)
        (Language.DefinableFunction.const decoders) (envDefined j) (levelsDefined (sorts i)))
  | both p q hp hq => exact (hp levels env levelsDefined envDefined).and (hq levels env levelsDefined envDefined)
  | either p q hp hq => exact (hp levels env levelsDefined envDefined).or (hq levels env levelsDefined envDefined)
  | implies p q hp hq => exact (hp levels env levelsDefined envDefined).imp (hq levels env levelsDefined envDefined)
  | all sort p ih =>
    apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinableRel.comp (P := fun x y : V => x ∈ y) (hP := by definability) (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction₃.comp (hF := typeAt_defined)
          (Language.DefinableFunction.const pool) (Language.DefinableFunction.const types)
          (Language.DefinableFunction.substitution (levelsDefined sort)
            (fun i => Language.DefinableFunction.projection i.succ)))
    · apply ih
      · intro i
        exact Language.DefinableFunction.substitution (levelsDefined i)
          (fun j => Language.DefinableFunction.projection j.succ)
      · intro i
        cases i using Fin.cases with
        | zero => exact Language.DefinableFunction.projection 0
        | succ i =>
          exact Language.DefinableFunction.substitution (envDefined i)
            (fun j => Language.DefinableFunction.projection j.succ)
  | ex sort p ih =>
    apply Language.Definable.exs
    apply Language.Definable.and
    · exact Language.DefinableRel.comp (P := fun x y : V => x ∈ y) (hP := by definability) (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction₃.comp (hF := typeAt_defined)
          (Language.DefinableFunction.const pool) (Language.DefinableFunction.const types)
          (Language.DefinableFunction.substitution (levelsDefined sort)
            (fun i => Language.DefinableFunction.projection i.succ)))
    · apply ih
      · intro i
        exact Language.DefinableFunction.substitution (levelsDefined i)
          (fun j => Language.DefinableFunction.projection j.succ)
      · intro i
        cases i using Fin.cases with
        | zero => exact Language.DefinableFunction.projection 0
        | succ i =>
          exact Language.DefinableFunction.substitution (envDefined i)
            (fun j => Language.DefinableFunction.projection j.succ)

theorem subset_uniform_defined {height n m : Nat} {sorts : Fin n → Fin height}
    {candidate : Fin height} (formula : TypedFormula (Fin.cases candidate sorts))
    (pool types books decoders : V)
    (levels : Fin height → (Fin m → V) → V) (parameters : Fin n → (Fin m → V) → V)
    (levelsDefined : ∀ i, Language.DefinableFunction ℒₛₑₜ (levels i))
    (parametersDefined : ∀ i, Language.DefinableFunction ℒₛₑₜ (parameters i)) :
    Language.DefinableFunction ℒₛₑₜ
      (fun v => formula.definedSubset pool types books decoders (fun i => levels i v) (fun i => parameters i v)) := by
  have encoded : Language.Definable ℒₛₑₜ (fun v : Fin (m + 1) → V => ∀ point,
      point ∈ v 0 ↔ point ∈ typeAt pool types (levels candidate (fun i => v i.succ)) ∧
        formula.Holds pool types books decoders (fun i => levels i (fun j => v j.succ))
          (point :> fun i => parameters i (fun j => v j.succ))) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional (by definability)
    apply Language.Definable.and
    · exact Language.DefinableRel.comp (P := fun x y : V => x ∈ y) (hP := by definability)
        (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction₃.comp (hF := typeAt_defined)
          (Language.DefinableFunction.const pool) (Language.DefinableFunction.const types)
          (Language.DefinableFunction.substitution (levelsDefined candidate)
            (fun i => Language.DefinableFunction.projection i.succ.succ)))
    · apply holds_uniform_defined
      · intro i
        exact Language.DefinableFunction.substitution (levelsDefined i)
          (fun j => Language.DefinableFunction.projection j.succ.succ)
      · intro i
        cases i using Fin.cases with
        | zero => exact Language.DefinableFunction.projection 0
        | succ i =>
          exact Language.DefinableFunction.substitution (parametersDefined i)
            (fun j => Language.DefinableFunction.projection j.succ.succ)
  exact encoded.of_iff fun v => by
    change v 0 = formula.definedSubset pool types books decoders
      (fun i => levels i (fun j => v j.succ)) (fun i => parameters i (fun j => v j.succ)) ↔ _
    rw [mem_ext_iff]
    simp only [formula.mem_definedSubset]

variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def formulaObject {length n : Nat} {sorts : Fin n → Fin (length + 2)}
    (levels : Fin (length + 2) → V) (candidate : Fin (length + 1))
    (formula : TypedFormula (Fin.cases candidate.castSucc sorts)) (parameters : Fin n → V) : V :=
  extensionChoice order (pool ladder top) (books ladder top) (decoders ladder top)
    (value (types ladder top) (levels candidate.succ)) (levels candidate.castSucc)
    (formula.definedSubset (pool ladder top) (types ladder top) (books ladder top)
      (decoders ladder top) levels parameters)

theorem formulaObject_uniform_defined {length n m : Nat} {sorts : Fin n → Fin (length + 2)}
    (candidate : Fin (length + 1)) (formula : TypedFormula (Fin.cases candidate.castSucc sorts))
    (levels : Fin (length + 2) → (Fin m → V) → V) (parameters : Fin n → (Fin m → V) → V)
    (levelsDefined : ∀ i, Language.DefinableFunction ℒₛₑₜ (levels i))
    (parametersDefined : ∀ i, Language.DefinableFunction ℒₛₑₜ (parameters i)) :
    Language.DefinableFunction ℒₛₑₜ
      (fun v => formulaObject ladder top (fun i => levels i v) candidate formula (fun i => parameters i v)) := by
  unfold formulaObject
  apply Language.DefinableFunction₃.comp
    (hF := extensionChoice_uniform_defined order (pool ladder top) (books ladder top) (decoders ladder top))
  · exact Language.DefinableFunction₂.comp (Language.DefinableFunction.const (types ladder top))
      (levelsDefined candidate.succ)
  · exact levelsDefined candidate.castSucc
  · exact subset_uniform_defined formula (pool ladder top) (types ladder top) (books ladder top)
      (decoders ladder top) levels parameters levelsDefined parametersDefined

theorem ordered_uniform_defined : Language.DefinableFunction₅ ℒₛₑₜ (orderedObject ladder top) := by
  change Language.DefinableFunction ℒₛₑₜ (fun v : Fin 5 → V =>
    TypedOperations.unorderedObject ladder top (v 1) (v 2) (singletonObject (v 0) (v 3))
      (TypedOperations.unorderedObject ladder top (v 0) (v 1) (v 3) (v 4)))
  apply Language.DefinableFunction₄.comp (hF := TypedOperations.unordered_uniform_defined ladder top)
  · exact Language.DefinableFunction.projection 1
  · exact Language.DefinableFunction.projection 2
  · exact Language.DefinableFunction₂.comp (hF := singletonObject_defined)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 3)
  · exact Language.DefinableFunction₄.comp (hF := TypedOperations.unordered_uniform_defined ladder top)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction.projection 3) (Language.DefinableFunction.projection 4)

theorem formulaObject_mem {length n : Nat} {sorts : Fin n → Fin (length + 2)}
    (levels : Fin (length + 2) → V) (candidate : Fin (length + 1))
    (formula : TypedFormula (Fin.cases candidate.castSucc sorts)) (parameters : Fin n → V)
    (upperIn : levels candidate.succ ∈ succ (top : V)) (upperProper : levels candidate.succ ≠ 0) :
    formulaObject ladder top levels candidate formula parameters ∈ value (types ladder top) (levels candidate.succ) :=
  extensionChoice_mem order _ _ _ _ _ _ ⟨emptyPreobject,empty_mem ladder top upperIn upperProper⟩

theorem formulaObject_extension {length n : Nat} {sorts : Fin n → Fin (length + 2)}
    (levels : Fin (length + 2) → V)
    (bounded : ∀ i, levels i ∈ succ (top : V)) (proper : ∀ i, levels i ≠ 0)
    (increases : ∀ i : Fin (length + 1), levels i.castSucc ∈ levels i.succ)
    (candidate : Fin (length + 1)) (formula : TypedFormula (Fin.cases candidate.castSucc sorts))
    (parameters : Fin n → V)
    (parameterType : ∀ i, parameters i ∈ value (types ladder top) (levels (sorts i))) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (formulaObject ladder top levels candidate formula parameters) (levels candidate.castSucc) =
        formula.definedSubset (pool ladder top) (types ladder top) (books ladder top)
          (decoders ladder top) levels parameters := by
  apply extensionChoice_spec
  obtain ⟨object,inside,contents⟩ := typed_comprehension_unrestricted ladder top levels bounded proper increases
    candidate formula parameters parameterType
  refine ⟨object,inside,mem_ext_iff.mpr fun point => ?_⟩
  rw [contents,formula.mem_definedSubset,typeAt_proper (proper candidate.castSucc)]

theorem formulaObject_spec {length n : Nat} {sorts : Fin n → Fin (length + 2)}
    (levels : Fin (length + 2) → V)
    (bounded : ∀ i, levels i ∈ succ (top : V)) (proper : ∀ i, levels i ≠ 0)
    (increases : ∀ i : Fin (length + 1), levels i.castSucc ∈ levels i.succ)
    (candidate : Fin (length + 1)) (formula : TypedFormula (Fin.cases candidate.castSucc sorts))
    (parameters : Fin n → V)
    (parameterType : ∀ i, parameters i ∈ value (types ladder top) (levels (sorts i))) (point : V) :
    point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (formulaObject ladder top levels candidate formula parameters) (levels candidate.castSucc) ↔
        point ∈ value (types ladder top) (levels candidate.castSucc) ∧
          formula.Holds (pool ladder top) (types ladder top) (books ladder top)
            (decoders ladder top) levels (point :> parameters) := by
  rw [formulaObject_extension ladder top levels bounded proper increases candidate formula parameters parameterType,
    formula.mem_definedSubset,typeAt_proper (proper candidate.castSucc)]

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
