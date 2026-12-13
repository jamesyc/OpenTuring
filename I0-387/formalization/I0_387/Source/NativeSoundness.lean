module
public import I0_387.Source.AXSemantics
public import I0_387.Source.SetSyntax
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.PowerHull

@[expose] public section

open OpenTuring.Search.CounterExpressions
namespace I0_387.Source.NativeSoundness

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open OpenTuring.SetTheory.Rank (boundedCollection_of_zf)
open OpenTuring.SetTheory (powerHull_container)
open OpenTuring.Calculus.TaggedExpressions (modelCodes)
open I0_387Native NativeSemantics AXSemantics
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

theorem bundleModel {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    BundleModel (fun x y : V => x ∈ y) where
  irrefl := mem_irrefl
  extensionality := fun _ _ h => mem_ext_iff.mpr h
  empty := ⟨∅, fun x => by simp⟩
  container := powerHull_container
  collect := by
    intro a b code s domain
    let R x y := Eval (fun x y : V => x ∈ y) (put (put s a x) b y) code
    have defined : ℒₛₑₜ-relation R := SetSyntax.definable_code_relation a b code s
    obtain ⟨bound, covers⟩ := boundedCollection_of_zf R defined domain
    let P y := ∃ x ∈ domain, R x y
    have property : ℒₛₑₜ-predicate P := by unfold P; definability
    let image := sep bound P property
    have member (y : V) : y ∈ image ↔ y ∈ bound ∧ P y := mem_sep_iff
    refine ⟨image, ?_, fun y inside => ?_⟩
    · intro x y inside holds
      obtain ⟨z, inBound, here⟩ := covers x inside ⟨y, holds⟩
      exact ⟨z, here, (member z).mpr ⟨inBound, x, inside, here⟩⟩
    · obtain ⟨x, _, holds⟩ := (member y).mp inside |>.2
      exact ⟨x, holds⟩

theorem arithmeticConstructors_nat :
    ArithmeticCalculus.constructors (V := Nat) = AXSemantics.constructors := by
  have operators (tag : Nat) : OpenTuring.Search.CounterExpressions.modelTag (V := Nat) 4 tag = tagged tag := by
    funext a b
    exact modelTag_nat tag a b
  simp only [ArithmeticCalculus.constructors, NativeRules.constructors, modelCodes, operators]
  rfl

theorem native_derivation_iff (C : CalculusConfig) (f : Nat) :
    C.Prov f ↔ Derives AXSemantics.constructors 0 C.choiceCode C.rankCode C.order f := by
  simpa only [arithmeticConstructors_nat, natCast_nat] using
    C.prov_iff_finite_derivation Nat.lt_wfRel.wf f

theorem no_standard_refutation {V : Type} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (C : CalculusConfig)
    (hChoice : V↓[ℒₛₑₜ] ⊧ SetSyntax.closedFormula C.choiceCode)
    (hRank : V↓[ℒₛₑₜ] ⊧ SetSyntax.closedFormula C.rankCode) :
    ¬ C.Prov (1 : Nat) := by
  intro proof
  let v : Nat → V := fun _ => Classical.arbitrary V
  have valid := derives_valid bundleModel
    ((SetSyntax.models_closedFormula _).mp hChoice)
    ((SetSyntax.models_closedFormula _).mp hRank) ((native_derivation_iff C _).mp proof)
  exact refutation_false (E := fun x y : V => x ∈ y) mem_irrefl v (valid v)

theorem revised_no_standard_refutation {V : Type} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hChoice : ∀ v : Nat → V, choice.eval (fun x y : V => x ∈ y) v)
    (hRank : ∀ v : Nat → V, revised.rank.eval (fun x y : V => x ∈ y) v) :
    ¬ CalculusConfig.revised.Prov (1 : Nat) := by
  apply no_standard_refutation (V := V) CalculusConfig.revised
  · apply (SetSyntax.models_closedFormula (V := V) _).mpr
    rw [CalculusConfig.revised_choice]
    intro v
    change Eval _ v (choice.code nativeOps)
    rw [← code_native]
    exact (eval_code _ _ _).mpr (hChoice v)
  · apply (SetSyntax.models_closedFormula (V := V) _).mpr
    rw [CalculusConfig.revised_rank]
    intro v
    change Eval _ v (revised.rank.code nativeOps)
    rw [← code_native]
    exact (eval_code _ _ _).mpr (hRank v)

end I0_387.Source.NativeSoundness
