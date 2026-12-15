module
public import OpenTuring.SetTheory.Supported.StageInvariantDefinability
public import OpenTuring.SetTheory.Order.ClosedLadderBounds

/-! Internal ordinal induction proves the ordinary invariant for the
actual recursively constructed tower. The top stage is only required to
be a subset of the outer pool; every strictly earlier proper stage is an
element of it. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.StageConstruction
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def VerifiedAt (level : V → V) (outer pool top typeGraph bookGraph decoderGraph actionGraph height : V) : Prop :=
  height ∈ succ top →
    value bookGraph height ⊆ level (succ height) ∧
    Decoding pool bookGraph height (typeAt pool typeGraph height) (value decoderGraph height) ∧
    (height ≠ 0 → OrdinaryStage pool typeGraph bookGraph decoderGraph actionGraph height) ∧
    (height ∈ top → height ≠ 0 → value typeGraph height ∈ outer)

theorem verifiedAt_defined (level : V → V) [ℒₛₑₜ-function₁[V] level]
    (outer pool top typeGraph bookGraph decoderGraph actionGraph : V) :
    ℒₛₑₜ-predicate[V] (VerifiedAt level outer pool top typeGraph bookGraph decoderGraph actionGraph) := by
  let _ := descriptorDomain_defines (V := V) |>.to_definable
  let _ := typeAt_defined (V := V)
  unfold VerifiedAt
  apply Language.Definable.imp (by definability)
  apply Language.Definable.and (by definability)
  apply Language.Definable.and
  · unfold Decoding
    definability
  apply Language.Definable.and
  · apply Language.Definable.imp (by definability)
    exact ordinaryStage_defined pool typeGraph bookGraph decoderGraph actionGraph
  · definability

theorem raw_values (level : V → V) [ℒₛₑₜ-function₁[V] level] (outer pool : V) {bound : V}
    (zeroIn : (0 : V) ∈ bound) :
    value (types level outer pool bound) 0 = Pool.atoms pool ∧
    value (books level outer pool bound) 0 = ∅ ∧
    value (decoders level outer pool bound) 0 = rawDecoder pool ∅ := by
  rw [types_value level outer pool zeroIn, books_value level outer pool zeroIn,
    decoders_value level outer pool zeroIn, data_zero level outer pool]
  simp only [rawStep, StageRecord.types_make, StageRecord.codes_make, StageRecord.decoder_make, and_self]

theorem closedLadder_verified {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V) :
    let _ := ladder.defined
    let outer := ladder.level top.succ
    let pool := ladder.level top
    let typeGraph := types ladder.level outer pool (succ (top : V))
    let bookGraph := books ladder.level outer pool (succ (top : V))
    let decoderGraph := decoders ladder.level outer pool (succ (top : V))
    let actionGraph := actions ladder.level outer pool (succ (top : V))
    ∀ height : Ordinal V,
      VerifiedAt ladder.level outer pool top typeGraph bookGraph decoderGraph actionGraph height := by
  let _ := ladder.defined
  let outer := ladder.level top.succ
  let pool := ladder.level top
  let typeGraph := types ladder.level outer pool (succ (top : V))
  let bookGraph := books ladder.level outer pool (succ (top : V))
  let decoderGraph := decoders ladder.level outer pool (succ (top : V))
  let actionGraph := actions ladder.level outer pool (succ (top : V))
  change ∀ height : Ordinal V, VerifiedAt ladder.level outer pool top typeGraph bookGraph decoderGraph actionGraph height
  apply transfinite_induction _ (verifiedAt_defined ladder.level outer pool top typeGraph bookGraph decoderGraph actionGraph)
  intro height induction
  intro heightIn
  have included : (height : V) ⊆ succ (top : V) :=
    top.succ.ordinal.toIsTransitive.transitive _ heightIn
  have heightLe : height ≤ top := by
    rcases mem_succ_iff.mp heightIn with same | before
    · exact le_of_eq (Ordinal.ext same)
    · exact le_of_lt before
  have closed : ClosedPool order pool := ladder.closed top
  have outerClosed : ClosedPool order outer := ladder.closed top.succ
  have poolInOuter : pool ∈ outer := ladder.level_in_next (le_refl top)
  have heightInPool : (height : V) ∈ pool := ladder.level_subset heightLe _ (ladder.index_self height)
  have heightInOuter : (height : V) ∈ outer := outerClosed.transitive.transitive _ poolInOuter _ heightInPool
  by_cases raw : (height : V) = 0
  · have zeroIn : (0 : V) ∈ succ (top : V) := raw ▸ heightIn
    have stored := raw_values ladder.level outer pool zeroIn
    change value bookGraph (height : V) ⊆ ladder.level (succ (height : V)) ∧
      Decoding pool bookGraph (height : V) (typeAt pool typeGraph height) (value decoderGraph height) ∧
      ((height : V) ≠ 0 → OrdinaryStage pool typeGraph bookGraph decoderGraph actionGraph height) ∧
      ((height : V) ∈ (top : V) → (height : V) ≠ 0 → value typeGraph height ∈ outer)
    rw [raw]
    refine ⟨?_, ?_, fun bad => (bad rfl).elim, fun _ bad => (bad rfl).elim⟩
    · rw [show value bookGraph 0 = ∅ from stored.2.1]
      exact empty_subset _
    · rw [typeAt_zero, show value decoderGraph 0 = rawDecoder pool ∅ from stored.2.2,
        rawDecoder_books_congr closed (first := (∅ : V)) (second := bookGraph)]
      exact raw_decoding closed bookGraph
  · have positive : (0 : V) ∈ (height : V) := by
      rw [zero_def]
      exact IsOrdinal.empty_mem_iff_nonempty.mpr (ne_empty_iff_isNonempty.mp (by simpa only [zero_def] using raw))
    have prior : ∀ beta ∈ (height : V),
        value bookGraph beta ⊆ ladder.level (succ beta) ∧
        Decoding pool bookGraph beta (typeAt pool typeGraph beta) (value decoderGraph beta) ∧
        (beta ≠ 0 → OrdinaryStage pool typeGraph bookGraph decoderGraph actionGraph beta) ∧
        (beta ∈ (top : V) → beta ≠ 0 → value typeGraph beta ∈ outer) := by
      intro beta betaIn
      exact induction (height.ordinal.of_mem betaIn).toOrdinal betaIn (included beta betaIn)
    have earlier : ∀ beta ∈ (height : V), beta ≠ 0 → value typeGraph beta ∈ outer := by
      intro beta betaIn proper
      exact (prior beta betaIn).2.2.2 (lt_of_lt_of_le (show (height.ordinal.of_mem betaIn).toOrdinal < height from betaIn) heightLe) proper
    have lowerCodes : LowerCodesIn (ladder.level height) bookGraph height := by
      intro beta betaIn _ code codeIn
      exact ladder.next_level_subset (show (height.ordinal.of_mem betaIn).toOrdinal < height from betaIn) code
        ((prior beta betaIn).1 code codeIn)
    have rawDecoderEq : value decoderGraph 0 = rawDecoder pool bookGraph := by
      exact (raw_values ladder.level outer pool (included 0 positive)).2.2 |>.trans (rawDecoder_books_congr closed)
    have earlierActions : ∀ beta ∈ (height : V), beta ≠ 0 →
        StageActionLaws pool bookGraph beta (typeAt pool typeGraph beta) (value actionGraph beta) := by
      intro beta betaIn proper
      rw [typeAt_proper proper]
      exact ((prior beta betaIn).2.2.1 proper).action
    have earlierDecoders : ∀ beta ∈ (height : V), beta ≠ 0 → ∀ graph ∈ automorphisms pool bookGraph beta,
        DecodingMaps pool bookGraph beta (value decoderGraph beta) graph (value (value actionGraph beta) graph) :=
      fun beta betaIn proper => ((prior beta betaIn).2.2.1 proper).decoder_maps
    have earlierLiterals : ∀ beta ∈ (height : V), beta ≠ 0 → ∀ graph ∈ automorphisms pool bookGraph beta,
        ∀ label ∈ Pool.labels pool,
        (⟨literal pool label, preobjectAct (lowerFamilies pool bookGraph actionGraph beta) graph (literal pool label)⟩ₖ : V) ∈
          value (value actionGraph beta) graph := by
      intro beta betaIn proper graph graphIn label labelIn
      have valid := (prior beta betaIn).2.2.1 proper
      exact valid.action_entries graph graphIn _ (valid.literals label labelIn)
    have equations : StageEquations ladder.level outer pool height typeGraph bookGraph decoderGraph actionGraph :=
      equations ladder.level outer pool height included heightIn raw
    have ordinary := ordinaryStage_of_equations equations closed heightInPool height.ordinal raw
      (ladder.closed height) (ladder.index_self height) (ladder.level_subset heightLe)
      (ladder.closed height.succ) (ladder.level_in_next (le_refl height))
      outerClosed poolInOuter heightInOuter earlier lowerCodes (fun beta betaIn => (prior beta betaIn).2.1)
      rawDecoderEq earlierActions earlierDecoders earlierLiterals
    refine ⟨equations.codes_subset, ?_, fun _ => ordinary, ?_⟩
    · rw [typeAt_proper raw]
      exact ordinary.decoding
    · intro before _
      exact type_bound_of_equations equations ordinary closed raw outerClosed
        (ladder.next_level_in_next (show height < top from before)) poolInOuter

end OpenTuring.SetTheory.Supported.StageConstruction
