module
public import OpenTuring.SetTheory.Supported.ParentCoordinates
public import OpenTuring.SetTheory.Supported.TokenClosures
public import OpenTuring.SetTheory.Graphs.TupleMapping

/-! Internal partial isomorphisms of the path structure, with closed
domain and range.  Every map is a represented graph in the host. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

def preservesTokenDataDef : SetTheorySemisentence 4 :=
  f“pool books level graph. ∀ source target, !atDef graph source target →
    !kpair.π₂.dfn source = !kpair.π₂.dfn target ∧
    (!Pool.isAtomDef (!kpair.π₁.dfn source) ↔ !Pool.isAtomDef (!kpair.π₁.dfn target)) ∧
    (!colouredDef pool books level source ↔ !colouredDef pool books level target) ∧
    (!colouredDef pool books level source →
      !colourSourceDef source = !colourSourceDef target ∧
      !colourCodeDef source = !colourCodeDef target ∧
      !mapsTupleDef graph (!parentCoordinatesDef pool source) (!parentCoordinatesDef pool target))”

def preservesIncidenceDef : SetTheorySemisentence 1 :=
  “graph. ∀ a b x y, !atDef graph a x → !atDef graph b y →
    (!tokenIncidenceDef a b ↔ !tokenIncidenceDef x y)”

def partialIsoDef : SetTheorySemisentence 4 :=
  f“pool books level graph. !IsFunction.dfn graph ∧ !Injective.dfn graph ∧
    !closedTokensDef pool books level (!domain.dfn graph) ∧
    !closedTokensDef pool books level (!range.dfn graph) ∧
    !preservesTokenDataDef pool books level graph ∧ !preservesIncidenceDef graph”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def PreservesTokenData (pool books level graph : V) : Prop := ∀ source target,
  (⟨source, target⟩ₖ : V) ∈ graph →
    tokenPath source = tokenPath target ∧
    (Pool.IsAtom (tokenVertex source) ↔ Pool.IsAtom (tokenVertex target)) ∧
    (Coloured pool books level source ↔ Coloured pool books level target) ∧
    (Coloured pool books level source → colourSource source = colourSource target ∧
      colourCode source = colourCode target ∧
      MapsTuple graph (parentCoordinates pool source) (parentCoordinates pool target))

def PreservesIncidence (graph : V) : Prop := ∀ a b x y,
  (⟨a, x⟩ₖ : V) ∈ graph → (⟨b, y⟩ₖ : V) ∈ graph →
    (TokenIncidence a b ↔ TokenIncidence x y)

structure PartialIso (pool books level graph : V) : Prop where
  function : IsFunction graph
  injective : Injective graph
  sourceClosed : ClosedTokens pool books level (domain graph)
  targetClosed : ClosedTokens pool books level (range graph)
  data : PreservesTokenData pool books level graph
  incidence : PreservesIncidence graph

theorem partialIso_iff (pool books level graph : V) : PartialIso pool books level graph ↔
    IsFunction graph ∧ Injective graph ∧ ClosedTokens pool books level (domain graph) ∧
      ClosedTokens pool books level (range graph) ∧ PreservesTokenData pool books level graph ∧
      PreservesIncidence graph :=
  ⟨fun h => ⟨h.function, h.injective, h.sourceClosed, h.targetClosed, h.data, h.incidence⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

theorem preservesTokenData_defines : Defined
    (fun v : Fin 4 → V => PreservesTokenData (v 0) (v 1) (v 2) (v 3)) preservesTokenDataDef :=
  .mk fun v => by
    simp [preservesTokenDataDef, at_defines.iff, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
      Pool.isAtom_defines.iff, coloured_defines.iff, colourSource_defines.iff, colourCode_defines.iff,
      mapsTuple_defines.iff, parentCoordinates_defines.iff, PreservesTokenData, tokenVertex, tokenPath]

theorem preservesIncidence_defines :
    Defined (fun v : Fin 1 → V => PreservesIncidence (v 0)) preservesIncidenceDef :=
  .mk fun v => by simp [preservesIncidenceDef, at_defines.iff, tokenIncidence_defines.iff, PreservesIncidence]

theorem partialIso_defines :
    Defined (fun v : Fin 4 → V => PartialIso (v 0) (v 1) (v 2) (v 3)) partialIsoDef :=
  .mk fun v => by
    simp [partialIsoDef, IsFunction.defined.iff, Injective.defined.iff, domain.defined.iff, range.defined.iff,
      closedTokens_defines.iff, preservesTokenData_defines.iff, preservesIncidence_defines.iff, partialIso_iff]

theorem partialIso_defined : Language.Definable ℒₛₑₜ
    (fun v : Fin 4 → V => PartialIso (v 0) (v 1) (v 2) (v 3)) := partialIso_defines.to_definable

namespace PartialIso

theorem source_type {pool books level graph source target : V} (iso : PartialIso pool books level graph)
    (entry : (⟨source, target⟩ₖ : V) ∈ graph) : TokenAt pool level source :=
  iso.sourceClosed.1 source (mem_domain_of_kpair_mem entry)

theorem target_type {pool books level graph source target : V} (iso : PartialIso pool books level graph)
    (entry : (⟨source, target⟩ₖ : V) ∈ graph) : TokenAt pool level target :=
  iso.targetClosed.1 target (mem_range_of_kpair_mem entry)

theorem paths {pool books level graph source target : V} (iso : PartialIso pool books level graph)
    (entry : (⟨source, target⟩ₖ : V) ∈ graph) : tokenPath source = tokenPath target :=
  (iso.data source target entry).1

theorem atoms {pool books level graph source target : V} (iso : PartialIso pool books level graph)
    (entry : (⟨source, target⟩ₖ : V) ∈ graph) :
    Pool.IsAtom (tokenVertex source) ↔ Pool.IsAtom (tokenVertex target) :=
  (iso.data source target entry).2.1

theorem colours {pool books level graph source target : V} (iso : PartialIso pool books level graph)
    (entry : (⟨source, target⟩ₖ : V) ∈ graph) :
    Coloured pool books level source ↔ Coloured pool books level target :=
  (iso.data source target entry).2.2.1

theorem coordinates {pool books level graph source target : V} (iso : PartialIso pool books level graph)
    (entry : (⟨source, target⟩ₖ : V) ∈ graph) (coloured : Coloured pool books level source) :
    MapsTuple graph (parentCoordinates pool source) (parentCoordinates pool target) :=
  ((iso.data source target entry).2.2.2 coloured).2.2

theorem reverse {pool books level graph : V} (iso : PartialIso pool books level graph) :
    PartialIso pool books level (reverseGraph graph) where
  function := IsFunction.of_mem (reverseGraph_function iso.injective)
  injective := reverseGraph_injective iso.function
  sourceClosed := by simpa only [domain_reverseGraph] using iso.targetClosed
  targetClosed := by simpa only [range_reverseGraph] using iso.sourceClosed
  data := by
    intro target source reversed
    have entry := reverseGraph_entry.mp reversed
    have preserved := iso.data source target entry
    refine ⟨preserved.1.symm, preserved.2.1.symm, preserved.2.2.1.symm, ?_⟩
    intro coloured
    have colours := preserved.2.2.2 (preserved.2.2.1.mpr coloured)
    exact ⟨colours.1.symm, colours.2.1.symm, colours.2.2.reverse⟩
  incidence := fun a b x y first second =>
    (iso.incidence x y a b (reverseGraph_entry.mp first) (reverseGraph_entry.mp second)).symm

theorem identity {order : DefinableGlobalWellOrder V} {pool books level Q : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (qClosed : ClosedTokens pool books level Q) :
    PartialIso pool books level (SetTheory.identity Q) := by
  have domainEq : domain (SetTheory.identity Q) = Q := domain_eq_of_mem_function (identity_mem_function Q)
  have rangeEq : range (SetTheory.identity Q) = Q := by
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_range_iff, kpair_mem_identity_iff]
    exact ⟨fun ⟨y, member, same⟩ => same ▸ member, fun member => ⟨x, member, rfl⟩⟩
  refine ⟨inferInstance, identity_injective Q, domainEq.symm ▸ qClosed, rangeEq.symm ▸ qClosed, ?_, ?_⟩
  · intro source target entry
    obtain ⟨sourceIn, rfl⟩ := kpair_mem_identity_iff.mp entry
    refine ⟨rfl, Iff.rfl, Iff.rfl, fun coloured => ⟨rfl, rfl, ?_⟩⟩
    apply MapsTuple.identity (coloured.coordinates_typed closed index).sequence
    intro child member
    exact qClosed.2 source sourceIn child (coloured.children_eq.symm ▸ member)
  · intro a b x y first second
    obtain ⟨_, rfl⟩ := kpair_mem_identity_iff.mp first
    obtain ⟨_, rfl⟩ := kpair_mem_identity_iff.mp second
    exact Iff.rfl

end PartialIso
end OpenTuring.SetTheory.Supported
