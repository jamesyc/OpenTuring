module
public import OpenTuring.SetTheory.Supported.NameArguments
public import OpenTuring.SetTheory.Supported.StageActionGraphs
public import OpenTuring.SetTheory.Actions.OrbitValues

/-! The decoder is an actual bounded relation graph. On the anchor orbit
it reads the transported named object, and off that orbit it reads the
canonical empty object. Uniqueness comes from proved pattern injectivity
and the neutral tuple-support calculation. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def NamedRead (small pool books decoders height families objects pair output : V) : Prop :=
  ∃ original, Name small pool books decoders height families objects original (kpair.π₁ pair) ∧
    OrbitValue (automorphisms pool books height) (preobjectAct families) emptyPreobject original
      (kpair.π₁ (kpair.π₁ pair)) (kpair.π₂ pair) output

theorem namedRead_defined (small pool books decoders height families objects : V) :
    ℒₛₑₜ-relation[V] (NamedRead small pool books decoders height families objects) := by
  let _ := name_defined small pool books decoders height families objects
  let _ := orbitValue_defined (automorphisms pool books height) (preobjectAct_defined families) (emptyPreobject : V)
  unfold NamedRead
  definability

noncomputable def namedDecoder (next small pool books decoders height families objects : V) : V :=
  boundedRelationGraph (nameDomain pool height (names next small pool books decoders height families objects)) objects
    (NamedRead small pool books decoders height families objects)
    (namedRead_defined small pool books decoders height families objects)

theorem namedDecoder_entry {next small pool books decoders height families objects pair output : V} :
    (⟨pair, output⟩ₖ : V) ∈ namedDecoder next small pool books decoders height families objects ↔
      pair ∈ nameDomain pool height (names next small pool books decoders height families objects) ∧
        output ∈ objects ∧ NamedRead small pool books decoders height families objects pair output :=
  boundedRelationGraph_reads

theorem namedDecoder_function {order : DefinableGlobalWellOrder V}
    {next small pool books decoders height families objects : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (action : GroupAction (tokens pool height) (automorphisms pool books height)
      (fun object => object ∈ objects) (preobjectAct families))
    (defaultIn : (emptyPreobject : V) ∈ objects)
    (unique : ∀ first second code, Name small pool books decoders height families objects first code →
      Name small pool books decoders height families objects second code → first = second) :
    namedDecoder next small pool books decoders height families objects ∈
      objects ^ nameDomain pool height (names next small pool books decoders height families objects) := by
  have group := automorphism_family closed heightIn books
  apply boundedRelationGraph_function
  intro pair member
  obtain ⟨source, named⟩ := (mem_names.mp (nameDomain_pair member).2.1).2
  obtain ⟨output, outputIn, read⟩ := action.orbitValue_exists
    (anchor := kpair.π₁ (kpair.π₁ pair)) (tuple := kpair.π₂ pair) named.object defaultIn
  refine ⟨output, ⟨outputIn, source, named, read⟩, ?_⟩
  rintro other ⟨_, original, originalName, otherRead⟩
  have same := unique source original (kpair.π₁ pair) named originalName
  subst original
  exact action.orbitValue_unique group named.object named.support otherRead read

theorem namedDecoder_commutes {order : DefinableGlobalWellOrder V}
    {next small pool books decoders height families objects graph code tuple mapped object : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (action : GroupAction (tokens pool height) (automorphisms pool books height)
      (fun object => object ∈ objects) (preobjectAct families))
    (graphIn : graph ∈ automorphisms pool books height)
    (mappedTyped : TokenTuple pool height mapped) (signature : SameSignature (kpair.π₁ code) mapped)
    (maps : MapsTuple graph tuple mapped)
    (entry : (⟨(⟨code, tuple⟩ₖ : V), object⟩ₖ : V) ∈
      namedDecoder next small pool books decoders height families objects) :
    (⟨(⟨code, mapped⟩ₖ : V), preobjectAct families graph object⟩ₖ : V) ∈
      namedDecoder next small pool books decoders height families objects := by
  obtain ⟨inside, objectIn, original, named, read⟩ := namedDecoder_entry.mp entry
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at named read
  have codeIn := ((nameDomain_reads closed).mp inside).1
  apply namedDecoder_entry.mpr
  refine ⟨(nameDomain_reads closed).mpr ⟨codeIn, mappedTyped, signature⟩,
    action.preserves graph graphIn object objectIn, original, ?_, ?_⟩
  · simpa only [kpair.π₁_kpair] using named
  · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using action.orbitValue_map
      (automorphism_family closed heightIn books) named.object
      (fun _ _ => movePreobject_empty _) read graphIn maps

theorem namedDecoder_support {order : DefinableGlobalWellOrder V}
    {next small pool books decoders height families objects code tuple object : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (included : small ⊆ pool)
    (action : GroupAction (tokens pool height) (automorphisms pool books height)
      (fun object => object ∈ objects) (preobjectAct families))
    (entry : (⟨(⟨code, tuple⟩ₖ : V), object⟩ₖ : V) ∈
      namedDecoder next small pool books decoders height families objects) :
    ObjectSupport pool books height families object (range tuple) := by
  obtain ⟨_, _, original, named, read⟩ := namedDecoder_entry.mp entry
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at named read
  exact action.orbitValue_support (automorphism_family closed heightIn books) named.object
    (fun _ _ => movePreobject_empty _) named.support (subset_trans named.anchor.entries (tokens_mono included)) read

end OpenTuring.SetTheory.Supported
