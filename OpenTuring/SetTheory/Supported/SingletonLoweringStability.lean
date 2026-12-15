module
public import OpenTuring.SetTheory.Supported.SingletonLoweringActions
public import OpenTuring.SetTheory.Supported.ObjectExtensionImages
public import OpenTuring.SetTheory.Supported.InducedActions

/-! Slice stability for extensions whose members have marked supports.
The higher action is the existing represented lowerFamilies construction.
The singleton application supplies the marked supports by raising supports
from a proper earlier level and taking their dependency closure. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem StageActionLaws.reversed {pool books height objects actions graph : V}
    (laws : StageActionLaws pool books height objects actions)
    (auto : Automorphism pool books height graph) :
    value actions (reverseGraph graph) = reverseGraph (value actions graph) := by
  have graphIn := (mem_automorphisms ..).mpr auto
  have reverseIn := (mem_automorphisms ..).mpr auto.reverse
  have equation := laws.compose graph graphIn (reverseGraph graph) reverseIn
  rw [auto.permutation.compose_reverse,laws.identity] at equation
  exact (laws.permutations graph graphIn).inverse_of_compose
    (laws.permutations _ reverseIn) equation.symm

theorem ObjectSupport.extension_slice_stable {order : DefinableGlobalWellOrder V}
    {pool types books decoders actions high middle middleTypes families objects object fixed : V}
    (closed : ClosedPool order pool) (middleIndex : middle ∈ pool) (highIndex : high ∈ pool)
    (highOrdinal : IsOrdinal high) (proper : middle ≠ 0) (below : middle ∈ high)
    (highLaws : LowerActionLaws pool types books high (lowerFamilies pool books actions high))
    (compatible : ∀ graph ∈ automorphisms pool books high,
      AlternatesCompatible pool types books decoders high
        (value (lowerFamilies pool books actions high) graph))
    (middleLaws : LowerActionLaws pool middleTypes books middle families)
    (stageLaws : StageActionLaws pool books middle objects (value actions middle))
    (stageLookup : value actions middle = stageActions pool books middle objects families)
    (formed : Preobject pool types high object)
    (support : ObjectSupport pool books high (lowerFamilies pool books actions high) object fixed)
    (fixedClosed : ClosedTokens pool books high fixed) (fixedFinite : InternallyFinite fixed)
    (extensionTyped : objectExtension pool books decoders object middle ⊆ objects)
    (memberSupports : ∀ member ∈ objectExtension pool books decoders object middle,
      Preobject pool middleTypes middle member ∧ ∃ points marker,
        ClosedTokens pool books middle points ∧ InternallyFinite points ∧
        (∀ token ∈ points, Marked marker token) ∧
        ObjectSupport pool books middle families member points) :
    Supports (automorphisms pool books middle)
      (fun graph => image (value (value actions middle) graph)
        (objectExtension pool books decoders object middle) =
          objectExtension pool books decoders object middle)
      (lowerSupportSlice pool middle high fixed) := by
  have forward : ∀ graph ∈ automorphisms pool books middle,
      Fixes graph (lowerSupportSlice pool middle high fixed) →
      image (value (value actions middle) graph) (objectExtension pool books decoders object middle) ⊆
        objectExtension pool books decoders object middle := by
    intro graph graphIn sliceFixed target targetIn
    obtain ⟨member,memberIn,edge⟩ := mem_relationImage.mp targetIn
    have auto := (mem_automorphisms ..).mp graphIn
    obtain ⟨memberFormed,points,marker,pointsClosed,pointsFinite,marked,memberSupport⟩ :=
      memberSupports member memberIn
    obtain ⟨lifted,liftedIn,fixed,agreement⟩ := auto.raise_action_extension closed middleIndex highIndex
      highOrdinal proper below pointsClosed pointsFinite marked fixedClosed fixedFinite sliceFixed
      middleLaws memberFormed memberSupport
    have higher := (mem_automorphisms ..).mp liftedIn
    have derivativeIn := (mem_automorphisms ..).mpr (higher.derivative closed highIndex highOrdinal below)
    have originalEdge := edge
    rw [stageLookup,stageActions_value graphIn] at originalEdge
    have targetEq := (stageAction_entry.mp originalEdge).2
    have raisedEdge : (⟨member,target⟩ₖ : V) ∈
        value (value (lowerFamilies pool books actions high) lifted) middle := by
      rw [lowerFamilies_lookup liftedIn below,lowerAction_proper proper,stageLookup,
        stageActions_value derivativeIn]
      exact stageAction_entry.mpr ⟨extensionTyped member memberIn,targetEq.trans agreement.symm⟩
    have stable := objectExtension_fixed_image (highLaws.permutations lifted liftedIn)
      (compatible lifted liftedIn) formed below (support lifted liftedIn fixed)
    exact stable ▸ mem_relationImage.mpr ⟨member,memberIn,raisedEdge⟩
  intro graph graphIn sliceFixed
  have auto := (mem_automorphisms ..).mp graphIn
  have reverseIn := (mem_automorphisms ..).mpr auto.reverse
  have backward := forward _ reverseIn sliceFixed.reverse
  apply SetTheory.subset_antisymm (forward graph graphIn sliceFixed)
  intro target member
  obtain ⟨previous,_,edge⟩ := exists_of_mem_function (stageLaws.permutations _ reverseIn).function
    target (extensionTyped target member)
  have previousIn := backward previous (mem_relationImage.mpr ⟨target,member,edge⟩)
  rw [stageLaws.reversed auto] at edge
  exact mem_relationImage.mpr ⟨previous,previousIn,reverseGraph_entry.mp edge⟩

end OpenTuring.SetTheory.Supported
