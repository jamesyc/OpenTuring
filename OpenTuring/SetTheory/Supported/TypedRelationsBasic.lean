module
public import OpenTuring.SetTheory.Supported.TypedOperationActions

/-! Concrete ordered pairs at three proper stages of the supported tower.
The construction uses the literal singleton object and the already selected
unordered-pair operation. Injectivity follows from typed extensionality and
the ordinary Kuratowski-pair calculation in the host set model. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs
open TypedOperations

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

private theorem upper_proper {lower upper : V} (below : lower ∈ upper) : upper ≠ 0 :=
  fun empty => not_mem_empty (by simpa only [empty,zero_def] using below)

noncomputable def orderedObject (lower middle upper first second : V) : V :=
  unorderedObject ladder top middle upper (singletonObject lower first)
    (unorderedObject ladder top lower middle first second)

theorem ordered_defined (lower middle upper : V) :
    ℒₛₑₜ-function₂[V] (orderedObject ladder top lower middle upper) := by
  unfold orderedObject
  apply Language.DefinableFunction₂.comp (hF := unordered_defined ladder top middle upper)
  · exact Language.DefinableFunction₁.comp (hF := singletonObject_at_defined lower)
      (Language.DefinableFunction.projection 0)
  · exact unordered_defined ladder top lower middle

theorem ordered_mem {lower middle upper : V}
    (upperIn : upper ∈ succ (top : V)) (upperProper : upper ≠ 0) (first second : V) :
    orderedObject ladder top lower middle upper first second ∈ value (types ladder top) upper :=
  unordered_mem ladder top upperIn upperProper _ _

theorem ordered_extension {lower middle upper first second : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0)
    (firstBelow : lower ∈ middle) (secondBelow : middle ∈ upper)
    (firstIn : first ∈ value (types ladder top) lower) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (orderedObject ladder top lower middle upper first second) middle =
        ({singletonObject lower first,unorderedObject ladder top lower middle first second} : V) := by
  have middleIn := top.succ.ordinal.toIsTransitive.transitive _ upperIn _ secondBelow
  exact unordered_extension ladder top upperIn (upper_proper firstBelow) secondBelow
    (singleton_mem ladder top middleIn lowerProper firstBelow firstIn)
    (unordered_mem ladder top middleIn (upper_proper firstBelow) first second)

private theorem unordered_map_congr (f : V → V) {a b c d : V}
    (same : ({a,b} : V) = {c,d}) : ({f a,f b} : V) = {f c,f d} := by
  have ha : a = c ∨ a = d := by
    have : a ∈ ({c,d} : V) := same ▸ (by simp)
    simpa only [mem_insert,mem_singleton_iff] using this
  have hb : b = c ∨ b = d := by
    have : b ∈ ({c,d} : V) := same ▸ (by simp)
    simpa only [mem_insert,mem_singleton_iff] using this
  have hc : c = a ∨ c = b := by
    have : c ∈ ({a,b} : V) := same.symm ▸ (by simp)
    simpa only [mem_insert,mem_singleton_iff] using this
  have hd : d = a ∨ d = b := by
    have : d ∈ ({a,b} : V) := same.symm ▸ (by simp)
    simpa only [mem_insert,mem_singleton_iff] using this
  apply mem_ext_iff.mpr
  intro point
  simp only [mem_insert,mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ha.elim (fun h => Or.inl (congrArg f h)) (fun h => Or.inr (congrArg f h))
    · exact hb.elim (fun h => Or.inl (congrArg f h)) (fun h => Or.inr (congrArg f h))
  · rintro (rfl | rfl)
    · exact hc.elim (fun h => Or.inl (congrArg f h)) (fun h => Or.inr (congrArg f h))
    · exact hd.elim (fun h => Or.inl (congrArg f h)) (fun h => Or.inr (congrArg f h))

theorem ordered_injective {lower middle upper first second first' second' : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0)
    (firstBelow : lower ∈ middle) (secondBelow : middle ∈ upper)
    (firstIn : first ∈ value (types ladder top) lower)
    (secondIn : second ∈ value (types ladder top) lower)
    (firstIn' : first' ∈ value (types ladder top) lower)
    (secondIn' : second' ∈ value (types ladder top) lower)
    (same : orderedObject ladder top lower middle upper first second =
      orderedObject ladder top lower middle upper first' second') :
    first = first' ∧ second = second' := by
  have middleIn := top.succ.ordinal.toIsTransitive.transitive _ upperIn _ secondBelow
  have outer := congrArg
    (fun object => objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object middle) same
  rw [ordered_extension ladder top upperIn lowerProper firstBelow secondBelow firstIn,
    ordered_extension ladder top upperIn lowerProper firstBelow secondBelow firstIn'] at outer
  have mapped := unordered_map_congr
    (fun object => objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object lower) outer
  rw [singletonObject_extension,singletonObject_extension,
    unordered_extension ladder top middleIn lowerProper firstBelow firstIn secondIn,
    unordered_extension ladder top middleIn lowerProper firstBelow firstIn' secondIn'] at mapped
  exact kpair_inj (show (⟨first,second⟩ₖ : V) = ⟨first',second'⟩ₖ from mapped)

theorem ordered_eq_iff {lower middle upper first second first' second' : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0)
    (firstBelow : lower ∈ middle) (secondBelow : middle ∈ upper)
    (firstIn : first ∈ value (types ladder top) lower)
    (secondIn : second ∈ value (types ladder top) lower)
    (firstIn' : first' ∈ value (types ladder top) lower)
    (secondIn' : second' ∈ value (types ladder top) lower) :
    orderedObject ladder top lower middle upper first second =
      orderedObject ladder top lower middle upper first' second' ↔
        first = first' ∧ second = second' := by
  constructor
  · exact ordered_injective ladder top upperIn lowerProper firstBelow secondBelow firstIn secondIn firstIn' secondIn'
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The lower graph is obtained along the two specified adjacent stages.
No identification with a derivative skipping the middle stage is used. -/
theorem ordered_action_entry {lower middle upper graph first second first' second' : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0)
    (firstBelow : lower ∈ middle) (secondBelow : middle ∈ upper)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) upper)
    (firstEdge : (⟨first,first'⟩ₖ : V) ∈
      value (value (actions ladder top) lower)
        (derivative (pool ladder top) lower middle
          (derivative (pool ladder top) middle upper graph)))
    (secondEdge : (⟨second,second'⟩ₖ : V) ∈
      value (value (actions ladder top) lower)
        (derivative (pool ladder top) lower middle
          (derivative (pool ladder top) middle upper graph))) :
    (⟨orderedObject ladder top lower middle upper first second,
      orderedObject ladder top lower middle upper first' second'⟩ₖ : V) ∈
        value (value (actions ladder top) upper) graph := by
  have middleIn := top.succ.ordinal.toIsTransitive.transitive _ upperIn _ secondBelow
  have middleGraphIn := (mem_automorphisms ..).mpr (((mem_automorphisms ..).mp graphIn).derivative
    (ladder.closed top) (index_in_pool ladder top upperIn) (top.succ.ordinal.of_mem upperIn) secondBelow)
  have firstType := mem_of_mem_functions
    (lowerAction_permutation ladder top middleIn lowerProper firstBelow middleGraphIn).function firstEdge
  exact unordered_action_entry ladder top upperIn (upper_proper firstBelow) secondBelow graphIn
    (singleton_action_entry ladder top middleIn lowerProper firstBelow middleGraphIn firstType.1 firstEdge)
    (unordered_action_entry ladder top middleIn lowerProper firstBelow middleGraphIn firstEdge secondEdge)

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
