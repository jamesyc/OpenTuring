module
public import OpenTuring.SetTheory.Supported.TowerVerification
public import OpenTuring.SetTheory.Supported.PriorStageActions

/-! Public access to the actual supported tower over one closed ladder.
All graph-valued fields are computed by internal ordinal recursion; the
semantic laws below are consequences of its checked induction. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def pool : V := ladder.level top
noncomputable def outer : V := ladder.level top.succ

noncomputable def types : V := by
  let _ := ladder.defined
  exact StageConstruction.types ladder.level (outer ladder top) (pool ladder top) (succ (top : V))
noncomputable def books : V := by
  let _ := ladder.defined
  exact StageConstruction.books ladder.level (outer ladder top) (pool ladder top) (succ (top : V))
noncomputable def decoders : V := by
  let _ := ladder.defined
  exact StageConstruction.decoders ladder.level (outer ladder top) (pool ladder top) (succ (top : V))
noncomputable def actions : V := by
  let _ := ladder.defined
  exact StageConstruction.actions ladder.level (outer ladder top) (pool ladder top) (succ (top : V))

noncomputable def maps (height : V) : V := lowerFamilies (pool ladder top) (books ladder top) (actions ladder top) height

theorem verified (height : Ordinal V) :
    StageConstruction.VerifiedAt ladder.level (outer ladder top) (pool ladder top) top
      (types ladder top) (books ladder top) (decoders ladder top) (actions ladder top) height :=
  StageConstruction.closedLadder_verified ladder top height

theorem decoding {height : V} (heightIn : height ∈ succ (top : V)) :
    Decoding (pool ladder top) (books ladder top) height (typeAt (pool ladder top) (types ladder top) height)
      (value (decoders ladder top) height) :=
  ((verified ladder top (top.succ.ordinal.of_mem heightIn).toOrdinal) heightIn).2.1

theorem ordinary {height : V} (heightIn : height ∈ succ (top : V)) (proper : height ≠ 0) :
    OrdinaryStage (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) (actions ladder top) height :=
  ((verified ladder top (top.succ.ordinal.of_mem heightIn).toOrdinal) heightIn).2.2.1 proper

theorem codes_subset {height : V} (heightIn : height ∈ succ (top : V)) :
    value (books ladder top) height ⊆ ladder.level (succ height) :=
  ((verified ladder top (top.succ.ordinal.of_mem heightIn).toOrdinal) heightIn).1

theorem type_bound {height : V} (below : height ∈ (top : V)) (proper : height ≠ 0) :
    value (types ladder top) height ∈ outer ladder top :=
  ((verified ladder top (top.ordinal.of_mem below).toOrdinal) (mem_succ_iff.mpr (Or.inr below))).2.2.2 below proper

theorem equations {height : V} (heightIn : height ∈ succ (top : V)) (proper : height ≠ 0) :
    StageConstruction.StageEquations ladder.level (outer ladder top) (pool ladder top) height
      (types ladder top) (books ladder top) (decoders ladder top) (actions ladder top) := by
  let _ := ladder.defined
  exact StageConstruction.equations ladder.level (outer ladder top) (pool ladder top)
    (top.succ.ordinal.of_mem heightIn).toOrdinal (top.succ.ordinal.toIsTransitive.transitive _ heightIn) heightIn proper

theorem zero_in_bound : (0 : V) ∈ succ (top : V) := by
  have bound : (⊥ : Ordinal V) < top.succ := lt_of_le_of_lt bot_le (Ordinal.lt_succ top)
  simpa only [Ordinal.lt_def, Ordinal.bot_val_eq, Ordinal.succ_val, zero_def] using bound

theorem raw_decoder : value (decoders ladder top) 0 = rawDecoder (pool ladder top) (books ladder top) := by
  let _ := ladder.defined
  exact (StageConstruction.raw_values ladder.level (outer ladder top) (pool ladder top) (zero_in_bound (V := V) top)).2.2 |>.trans
    (rawDecoder_books_congr (ladder.closed top))

theorem index_le {height : V} (heightIn : height ∈ succ (top : V)) :
    (top.succ.ordinal.of_mem heightIn).toOrdinal ≤ top := by
  rcases mem_succ_iff.mp heightIn with same | before
  · exact le_of_eq (Ordinal.ext same)
  · exact le_of_lt before

theorem index_in_pool {height : V} (heightIn : height ∈ succ (top : V)) : height ∈ pool ladder top :=
  ladder.level_subset (index_le top heightIn) _ (ladder.index_self (top.succ.ordinal.of_mem heightIn).toOrdinal)

theorem previous_in_top {height beta : V} (heightIn : height ∈ succ (top : V)) (below : beta ∈ height) : beta ∈ (top : V) :=
  lt_of_lt_of_le (show (top.succ.ordinal.of_mem (top.succ.ordinal.toIsTransitive.transitive _ heightIn _ below)).toOrdinal <
    (top.succ.ordinal.of_mem heightIn).toOrdinal from below) (index_le top heightIn)

theorem lower_codes {height : V} (heightIn : height ∈ succ (top : V)) :
    ∀ beta ∈ height, beta ≠ 0 → value (books ladder top) beta ⊆ pool ladder top := by
  intro beta below _ code codeIn
  have betaIn := top.succ.ordinal.toIsTransitive.transitive _ heightIn _ below
  exact ladder.next_level_subset (show (top.succ.ordinal.of_mem betaIn).toOrdinal < top from previous_in_top top heightIn below) code
    (codes_subset ladder top betaIn code codeIn)

theorem lower_decoding {height : V} (heightIn : height ∈ succ (top : V)) :
    ∀ beta ∈ height, Decoding (pool ladder top) (books ladder top) beta
      (typeAt (pool ladder top) (types ladder top) beta) (value (decoders ladder top) beta) :=
  fun _ below => decoding ladder top (top.succ.ordinal.toIsTransitive.transitive _ heightIn _ below)

theorem lower_ordinary {height : V} (heightIn : height ∈ succ (top : V)) :
    ∀ beta ∈ height, beta ≠ 0 →
      OrdinaryStage (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) (actions ladder top) beta :=
  fun _ below proper => ordinary ladder top (top.succ.ordinal.toIsTransitive.transitive _ heightIn _ below) proper

theorem lower_bounds {height : V} (heightIn : height ∈ succ (top : V)) :
    ∀ beta ∈ height, beta ≠ 0 → value (types ladder top) beta ∈ outer ladder top :=
  fun _ below proper => type_bound ladder top (previous_in_top top heightIn below) proper

theorem lower_actions {height : V} (heightIn : height ∈ succ (top : V)) :
    LowerActionLaws (pool ladder top) (types ladder top) (books ladder top) height (maps ladder top height) :=
  ordinary_lower_actions (ladder.closed top) (index_in_pool ladder top heightIn)
    (top.succ.ordinal.of_mem heightIn) (lower_ordinary ladder top heightIn)

theorem alternates {height : V} (heightIn : height ∈ succ (top : V)) :
    ∀ graph ∈ automorphisms (pool ladder top) (books ladder top) height,
      AlternatesCompatible (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) height
        (value (maps ladder top height) graph) :=
  ordinary_alternates (ladder.closed top) (index_in_pool ladder top heightIn) (top.succ.ordinal.of_mem heightIn)
    (raw_decoder ladder top) (lower_decoding ladder top heightIn) (lower_ordinary ladder top heightIn)

theorem comprehension {height level X support : V}
    (heightIn : height ∈ succ (top : V)) (proper : height ≠ 0)
    (below : level ∈ height) (typed : X ⊆ typeAt (pool ladder top) (types ladder top) level)
    (finite : InternallyFinite support) (supportType : support ⊆ tokens (pool ladder top) height)
    (stable : ∀ graph ∈ automorphisms (pool ladder top) (books ladder top) height, Fixes graph support →
      image (value (value (maps ladder top height) graph) level) X = X) :
    ∃ object ∈ value (types ladder top) height,
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object level = X ∧
      ObjectSupport (pool ladder top) (books ladder top) height (maps ladder top height) object support := by
  have poolIn := ladder.level_in_next (le_refl top)
  exact ordinary_stage_comprehension (equations ladder top heightIn proper) (ladder.closed top)
    (index_in_pool ladder top heightIn) (top.succ.ordinal.of_mem heightIn) (ladder.closed top.succ) poolIn
    ((ladder.closed top.succ).transitive.transitive _ poolIn _ (index_in_pool ladder top heightIn))
    (lower_bounds ladder top heightIn) (lower_codes ladder top heightIn) (lower_decoding ladder top heightIn)
    (raw_decoder ladder top) (lower_ordinary ladder top heightIn) below typed finite supportType stable

theorem extensionality {height level first second : V}
    (heightIn : height ∈ succ (top : V)) (proper : height ≠ 0) (below : level ∈ height) (levelProper : level ≠ 0)
    (firstIn : first ∈ value (types ladder top) height) (secondIn : second ∈ value (types ladder top) height)
    (same : objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first level =
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second level) : first = second :=
  retained_extensionality (ladder.closed top) (index_in_pool ladder top heightIn)
    ((ladder.closed top).transitive.transitive _ (index_in_pool ladder top heightIn) _ below) levelProper
    (lower_codes ladder top heightIn) (lower_decoding ladder top heightIn)
    ((ordinary ladder top heightIn proper).supported first firstIn).1
    ((ordinary ladder top heightIn proper).supported second secondIn).1 same

end OpenTuring.SetTheory.Supported.Tower
