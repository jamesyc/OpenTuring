module
public import OpenTuring.SetTheory.Supported.PatternInjectivity

/-! Names consist of a small support tuple and the actual small pattern.
The represented name set is obtained by Separation; pattern injectivity
proves that a name determines a unique source object. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Name (small pool books decoders height families objects object code : V) : Prop :=
  object ∈ objects ∧ TokenTuple small height (kpair.π₁ code) ∧
    ObjectSupport pool books height families object (range (kpair.π₁ code)) ∧
    code = (⟨kpair.π₁ code, pattern small pool books decoders object⟩ₖ : V)

theorem name_defined (small pool books decoders height families objects : V) :
    ℒₛₑₜ-relation[V] (Name small pool books decoders height families objects) := by
  let _ := tokenTuple_defined (V := V)
  let _ := objectSupport_defined pool books height families
  let _ := pattern_defined small pool books decoders
  unfold Name
  definability

theorem Name.object {small pool books decoders height families objects object code : V}
    (named : Name small pool books decoders height families objects object code) : object ∈ objects := named.1

theorem Name.anchor {small pool books decoders height families objects object code : V}
    (named : Name small pool books decoders height families objects object code) :
    TokenTuple small height (kpair.π₁ code) := named.2.1

theorem Name.support {small pool books decoders height families objects object code : V}
    (named : Name small pool books decoders height families objects object code) :
    ObjectSupport pool books height families object (range (kpair.π₁ code)) := named.2.2.1

theorem Name.pattern {small pool books decoders height families objects object code : V}
    (named : Name small pool books decoders height families objects object code) :
    kpair.π₂ code = Supported.pattern small pool books decoders object := by
  simpa only [kpair.π₂_kpair] using congrArg kpair.π₂ named.2.2.2

theorem Name.pair {small pool books decoders height families objects object tuple : V}
    (objectIn : object ∈ objects) (anchor : TokenTuple small height tuple)
    (support : ObjectSupport pool books height families object (range tuple)) :
    Name small pool books decoders height families objects object
      (⟨tuple, Supported.pattern small pool books decoders object⟩ₖ : V) := by
  simp only [Name, kpair.π₁_kpair]
  exact ⟨objectIn, anchor, support, True.intro⟩

noncomputable def names (next small pool books decoders height families objects : V) : V :=
  sep next (fun code => ∃ object, Name small pool books decoders height families objects object code) (by
    let _ := name_defined small pool books decoders height families objects
    definability)

theorem mem_names {next small pool books decoders height families objects code : V} :
    code ∈ names next small pool books decoders height families objects ↔
      code ∈ next ∧ ∃ object, Name small pool books decoders height families objects object code := mem_sep_iff

theorem Name.in_names {order : DefinableGlobalWellOrder V}
    {next small pool books decoders height families objects object code : V}
    (smallClosed : ClosedPool order small) (nextClosed : ClosedPool order next) (smallIn : small ∈ next)
    (levelIn : kpair.π₁ object ∈ next)
    (named : Name small pool books decoders height families objects object code) :
    code ∈ names next small pool books decoders height families objects := by
  apply mem_names.mpr
  refine ⟨?_, object, named⟩
  rw [named.2.2.2]
  exact nextClosed.orderedPair
    (nextClosed.transitive.transitive _ smallIn _ (named.anchor.in_closedPool smallClosed))
    (pattern_in_pool nextClosed smallIn levelIn)

theorem Name.unique {order : DefinableGlobalWellOrder V}
    {small pool types books decoders height families objects first second code : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (smallClosed : ClosedPool order small) (smallIndex : height ∈ small) (included : small ⊆ pool)
    (codes : LowerCodesIn small books height)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (permutations : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      Permutation (typeAt pool types beta) (value (value families graph) beta))
    (commutes : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      DecodingMaps pool books beta (value decoders beta) (derivative pool beta height graph)
        (value (value families graph) beta))
    (formed : ∀ object ∈ objects, Preobject pool types height object)
    (one : Name small pool books decoders height families objects first code)
    (two : Name small pool books decoders height families objects second code) : first = second :=
  pattern_injective_on_support closed heightIn ordinal smallClosed smallIndex included codes decoding
    permutations commutes one.anchor.range_finite one.anchor.entries
    (formed first one.object) (formed second two.object) one.support two.support (one.pattern.symm.trans two.pattern)

end OpenTuring.SetTheory.Supported
