module
public import OpenTuring.SetTheory.Supported.AutomorphismOperations
public import OpenTuring.SetTheory.Graphs.CompatibleUnion

/-! Compatible closed diagrams can be united.  All cross-incidence and
overlap conditions are explicit; no free-amalgamation principle is assumed. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ClosedTokens.union {pool books level first second : V}
    (one : ClosedTokens pool books level first) (two : ClosedTokens pool books level second) :
    ClosedTokens pool books level (first ∪ second) := by
  constructor
  · intro token member
    exact (mem_union_iff.mp member).elim (one.1 token) (two.1 token)
  · intro token member child childIn
    exact (mem_union_iff.mp member).elim
      (fun hit => mem_union_iff.mpr (.inl (one.2 token hit child childIn)))
      (fun hit => mem_union_iff.mpr (.inr (two.2 token hit child childIn)))

theorem ClosedTokens.inter {pool books level first second : V}
    (one : ClosedTokens pool books level first) (two : ClosedTokens pool books level second) :
    ClosedTokens pool books level (first ∩ second) :=
  ⟨fun token member => one.1 token (mem_inter_iff.mp member).1,
    fun token member child childIn => mem_inter_iff.mpr
      ⟨one.2 token (mem_inter_iff.mp member).1 child childIn,
        two.2 token (mem_inter_iff.mp member).2 child childIn⟩⟩

theorem PartialIso.union {pool books level first second : V}
    (one : PartialIso pool books level first) (two : PartialIso pool books level second)
    (agree : ∀ x y z, (⟨x, y⟩ₖ : V) ∈ first → (⟨x, z⟩ₖ : V) ∈ second → y = z)
    (inject : ∀ x y z, (⟨x, z⟩ₖ : V) ∈ first → (⟨y, z⟩ₖ : V) ∈ second → x = y)
    (crossLeft : ∀ a b x y, (⟨a, x⟩ₖ : V) ∈ first → (⟨b, y⟩ₖ : V) ∈ second →
      (TokenIncidence a b ↔ TokenIncidence x y))
    (crossRight : ∀ a b x y, (⟨a, x⟩ₖ : V) ∈ first → (⟨b, y⟩ₖ : V) ∈ second →
      (TokenIncidence b a ↔ TokenIncidence y x)) :
    PartialIso pool books level (first ∪ second) := by
  refine ⟨compatible_union_function one.function two.function agree,
    compatible_union_injective one.injective two.injective inject,
    (domain_union (R₁ := first) (R₂ := second)).symm ▸ one.sourceClosed.union two.sourceClosed,
    (range_union (R₁ := first) (R₂ := second)).symm ▸ one.targetClosed.union two.targetClosed, ?_, ?_⟩
  · intro source target entry
    have extend {graph : V} (iso : PartialIso pool books level graph) (included : graph ⊆ first ∪ second)
        (edge : (⟨source, target⟩ₖ : V) ∈ graph) :
        tokenPath source = tokenPath target ∧
        (Pool.IsAtom (tokenVertex source) ↔ Pool.IsAtom (tokenVertex target)) ∧
        (Coloured pool books level source ↔ Coloured pool books level target) ∧
        (Coloured pool books level source → colourSource source = colourSource target ∧
          colourCode source = colourCode target ∧
          MapsTuple (first ∪ second) (parentCoordinates pool source) (parentCoordinates pool target)) := by
      have data := iso.data source target edge
      refine ⟨data.1, data.2.1, data.2.2.1, ?_⟩
      intro coloured
      have coordinates := data.2.2.2 coloured
      exact ⟨coordinates.1, coordinates.2.1, coordinates.2.2.mono included⟩
    exact (mem_union_iff.mp entry).elim
      (extend one (fun _ member => mem_union_iff.mpr (.inl member)))
      (extend two (fun _ member => mem_union_iff.mpr (.inr member)))
  · intro a b x y firstEdge secondEdge
    rcases mem_union_iff.mp firstEdge with firstIn | secondIn
    · exact (mem_union_iff.mp secondEdge).elim (one.incidence a b x y firstIn) (crossLeft a b x y firstIn)
    · exact (mem_union_iff.mp secondEdge).elim (fun hit => crossRight b a y x hit secondIn)
        (two.incidence a b x y secondIn)

theorem Automorphism.adjoin_identity {order : DefinableGlobalWellOrder V}
    {pool books level graph source fixed : V} (closed : ClosedPool order pool) (index : level ∈ pool)
    (auto : Automorphism pool books level graph)
    (sourceClosed : ClosedTokens pool books level source) (fixedClosed : ClosedTokens pool books level fixed)
    (overlap : ∀ point ∈ source, point ∈ fixed → (⟨point, point⟩ₖ : V) ∈ graph)
    (imageOverlap : ∀ point ∈ source, ∀ target ∈ fixed, (⟨point, target⟩ₖ : V) ∈ graph → point = target)
    (crossLeft : ∀ point ∈ source, ∀ target, (⟨point, target⟩ₖ : V) ∈ graph → ∀ other ∈ fixed,
      (TokenIncidence point other ↔ TokenIncidence target other))
    (crossRight : ∀ point ∈ source, ∀ target, (⟨point, target⟩ₖ : V) ∈ graph → ∀ other ∈ fixed,
      (TokenIncidence other point ↔ TokenIncidence other target)) :
    PartialIso pool books level (SetTheory.restrict graph source ∪ SetTheory.identity fixed) := by
  let _ := auto.function
  apply (auto.restrict sourceClosed).union (PartialIso.identity closed index fixedClosed)
  · intro x y z first second
    obtain ⟨zIn, same⟩ := kpair_mem_identity_iff.mp second
    have firstData := kpair_mem_restrict_iff.mp first
    exact (IsFunction.unique firstData.1 (overlap x firstData.2 zIn)).trans same
  · intro x y z first second
    obtain ⟨yIn, same⟩ := kpair_mem_identity_iff.mp second
    obtain ⟨edge, xIn⟩ := kpair_mem_restrict_iff.mp first
    exact (imageOverlap x xIn z (same ▸ yIn) edge).trans same.symm
  · intro a b x y first second
    obtain ⟨bIn, rfl⟩ := kpair_mem_identity_iff.mp second
    obtain ⟨edge, aIn⟩ := kpair_mem_restrict_iff.mp first
    exact crossLeft a aIn x edge b bIn
  · intro a b x y first second
    obtain ⟨bIn, rfl⟩ := kpair_mem_identity_iff.mp second
    obtain ⟨edge, aIn⟩ := kpair_mem_restrict_iff.mp first
    exact crossRight a aIn x edge b bIn

end OpenTuring.SetTheory.Supported
