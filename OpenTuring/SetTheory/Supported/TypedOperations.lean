module
public import OpenTuring.SetTheory.Supported.TypedOperationSelection
public import OpenTuring.SetTheory.Supported.TypedLowering
public import OpenTuring.SetTheory.Supported.TypedExtensionality

/-! Definable unordered-pair, intersection, and relative-complement
operations on two actual proper stages of the constructed tower. Their
output objects are selected by the fixed host order, and their required
extensions are proved to exist by typed comprehension. The singleton
operation is the already constructed literal `singletonObject`.

The level arguments are arbitrary internal ordinals satisfying the stated
bounds. Definability here holds in the object arguments with the selected
two levels fixed. This file does not assert uniform evaluation of all
operation symbols or finite-bank existence. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedOperations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

private theorem upper_proper {lower upper : V} (below : lower ∈ upper) : upper ≠ 0 :=
  fun empty => not_mem_empty (by simpa only [empty,zero_def] using below)

theorem two_stage_comprehension {n : Nat} {sorts : Fin n → Fin 2}
    {lower upper : V} (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0)
    (below : lower ∈ upper)
    (formula : TypedFormula (Fin.cases (0 : Fin 2) sorts)) (parameters : Fin n → V)
    (parameterType : ∀ i, parameters i ∈ value (types ladder top) (![lower,upper] (sorts i))) :
    ∃ object ∈ value (types ladder top) upper,
      ∀ point, point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object lower ↔
        point ∈ value (types ladder top) lower ∧
          formula.Holds (pool ladder top) (types ladder top) (books ladder top)
            (decoders ladder top) ![lower,upper] (point :> parameters) := by
  have lowerIn := top.succ.ordinal.toIsTransitive.transitive _ upperIn _ below
  have upperProper := upper_proper below
  have bounded : ∀ i : Fin 2, ![lower,upper] i ∈ succ (top : V) := by
    refine Fin.cases lowerIn ?_
    intro i
    rw [Fin.fin_one_eq_zero i]
    exact upperIn
  have proper : ∀ i : Fin 2, ![lower,upper] i ≠ 0 := by
    refine Fin.cases lowerProper ?_
    intro i
    rw [Fin.fin_one_eq_zero i]
    exact upperProper
  have increasing : ∀ i : Fin 1, ![lower,upper] i.castSucc ∈ ![lower,upper] i.succ := by
    intro i
    rw [Fin.fin_one_eq_zero i]
    exact below
  exact typed_comprehension_unrestricted ladder top ![lower,upper] bounded proper increasing
    (0 : Fin 1) formula parameters parameterType

private def unorderedFormula : TypedFormula (Fin.cases (0 : Fin 2) ![0,0]) :=
  .either (.equal 0 1 rfl) (.equal 0 2 rfl)

private def intersectionFormula : TypedFormula (Fin.cases (0 : Fin 2) ![1,1]) :=
  .both (.member 0 1 rfl) (.member 0 2 rfl)

private def complementFormula : TypedFormula (Fin.cases (0 : Fin 2) ![1]) :=
  .implies (.member 0 1 rfl) .falsity

theorem unordered_exists {lower upper first second : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (firstIn : first ∈ value (types ladder top) lower)
    (secondIn : second ∈ value (types ladder top) lower) :
    ∃ object ∈ value (types ladder top) upper,
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object lower = ({first,second} : V) := by
  obtain ⟨object,inside,contents⟩ := two_stage_comprehension ladder top upperIn lowerProper below
    unorderedFormula ![first,second] (by
      refine Fin.cases firstIn ?_
      intro i
      rw [Fin.fin_one_eq_zero i]
      exact secondIn)
  refine ⟨object,inside,mem_ext_iff.mpr fun point => ?_⟩
  rw [contents,mem_insert,mem_singleton_iff]
  change (point ∈ value (types ladder top) lower ∧ (point = first ∨ point = second)) ↔ _
  refine ⟨And.right,fun same => ⟨?_,same⟩⟩
  rcases same with rfl | rfl
  · exact firstIn
  · exact secondIn

theorem intersection_exists {lower upper first second : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (firstIn : first ∈ value (types ladder top) upper)
    (secondIn : second ∈ value (types ladder top) upper) :
    ∃ object ∈ value (types ladder top) upper,
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object lower =
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first lower ∩
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second lower := by
  obtain ⟨object,inside,contents⟩ := two_stage_comprehension ladder top upperIn lowerProper below
    intersectionFormula ![first,second] (by
      refine Fin.cases firstIn ?_
      intro i
      rw [Fin.fin_one_eq_zero i]
      exact secondIn)
  refine ⟨object,inside,mem_ext_iff.mpr fun point => ?_⟩
  rw [contents,mem_inter_iff]
  change (point ∈ value (types ladder top) lower ∧
    (point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first lower ∧
      point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second lower)) ↔ _
  exact ⟨And.right,fun both =>
    ⟨extension_typed ladder top upperIn (upper_proper below) lowerProper below firstIn point both.1,both⟩⟩

theorem complement_exists {lower upper object : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (objectIn : object ∈ value (types ladder top) upper) :
    ∃ result ∈ value (types ladder top) upper,
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) result lower =
        value (types ladder top) lower \
          objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object lower := by
  obtain ⟨result,inside,contents⟩ := two_stage_comprehension ladder top upperIn lowerProper below
    complementFormula ![object] (by intro i; rw [Fin.fin_one_eq_zero i]; exact objectIn)
  refine ⟨result,inside,mem_ext_iff.mpr fun point => ?_⟩
  rw [contents,mem_sdiff_iff]
  rfl

noncomputable def unorderedObject (lower upper first second : V) : V :=
  extensionChoice order (pool ladder top) (books ladder top) (decoders ladder top)
    (value (types ladder top) upper) lower ({first,second} : V)

noncomputable def intersectionObject (lower upper first second : V) : V :=
  extensionChoice order (pool ladder top) (books ladder top) (decoders ladder top)
    (value (types ladder top) upper) lower
    (objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first lower ∩
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second lower)

noncomputable def complementObject (lower upper object : V) : V :=
  extensionChoice order (pool ladder top) (books ladder top) (decoders ladder top)
    (value (types ladder top) upper) lower
    (value (types ladder top) lower \
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object lower)

theorem unordered_defined (lower upper : V) :
    ℒₛₑₜ-function₂[V] (unorderedObject ladder top lower upper) := by
  let _ := extensionChoice_defined order (pool ladder top) (books ladder top) (decoders ladder top)
    (value (types ladder top) upper) lower
  unfold unorderedObject
  definability

theorem intersection_defined (lower upper : V) :
    ℒₛₑₜ-function₂[V] (intersectionObject ladder top lower upper) := by
  unfold intersectionObject
  apply Language.DefinableFunction₁.comp (hF :=
    extensionChoice_defined order (pool ladder top) (books ladder top) (decoders ladder top)
      (value (types ladder top) upper) lower)
  apply Language.DefinableFunction₂.comp
  · exact Language.DefinableFunction₁.comp
      (hF := objectExtension_at_defined (pool ladder top) (books ladder top) (decoders ladder top) lower)
      (Language.DefinableFunction.projection 0)
  · exact Language.DefinableFunction₁.comp
      (hF := objectExtension_at_defined (pool ladder top) (books ladder top) (decoders ladder top) lower)
      (Language.DefinableFunction.projection 1)

theorem complement_defined (lower upper : V) :
    ℒₛₑₜ-function₁[V] (complementObject ladder top lower upper) := by
  let _ := extensionChoice_defined order (pool ladder top) (books ladder top) (decoders ladder top)
    (value (types ladder top) upper) lower
  let _ := objectExtension_at_defined (pool ladder top) (books ladder top) (decoders ladder top) lower
  unfold complementObject
  definability

theorem unordered_mem {lower upper : V}
    (upperIn : upper ∈ succ (top : V)) (upperProper : upper ≠ 0) (first second : V) :
    unorderedObject ladder top lower upper first second ∈ value (types ladder top) upper :=
  extensionChoice_mem order _ _ _ _ _ _ ⟨emptyPreobject,empty_mem ladder top upperIn upperProper⟩

theorem intersection_mem {lower upper : V}
    (upperIn : upper ∈ succ (top : V)) (upperProper : upper ≠ 0) (first second : V) :
    intersectionObject ladder top lower upper first second ∈ value (types ladder top) upper :=
  extensionChoice_mem order _ _ _ _ _ _ ⟨emptyPreobject,empty_mem ladder top upperIn upperProper⟩

theorem complement_mem {lower upper : V}
    (upperIn : upper ∈ succ (top : V)) (upperProper : upper ≠ 0) (object : V) :
    complementObject ladder top lower upper object ∈ value (types ladder top) upper :=
  extensionChoice_mem order _ _ _ _ _ _ ⟨emptyPreobject,empty_mem ladder top upperIn upperProper⟩

theorem unordered_extension {lower upper first second : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (firstIn : first ∈ value (types ladder top) lower)
    (secondIn : second ∈ value (types ladder top) lower) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (unorderedObject ladder top lower upper first second) lower = ({first,second} : V) :=
  extensionChoice_spec order _ _ _ _ _ _ (unordered_exists ladder top upperIn lowerProper below firstIn secondIn)

theorem intersection_extension {lower upper first second : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (firstIn : first ∈ value (types ladder top) upper)
    (secondIn : second ∈ value (types ladder top) upper) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (intersectionObject ladder top lower upper first second) lower =
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first lower ∩
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second lower :=
  extensionChoice_spec order _ _ _ _ _ _ (intersection_exists ladder top upperIn lowerProper below firstIn secondIn)

theorem complement_extension {lower upper object : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (objectIn : object ∈ value (types ladder top) upper) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (complementObject ladder top lower upper object) lower =
        value (types ladder top) lower \
          objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object lower :=
  extensionChoice_spec order _ _ _ _ _ _ (complement_exists ladder top upperIn lowerProper below objectIn)

end OpenTuring.SetTheory.Supported.Tower.TypedOperations
