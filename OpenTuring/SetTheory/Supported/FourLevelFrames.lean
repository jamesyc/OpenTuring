module
public import OpenTuring.SetTheory.Supported.BadSupportPaths
public import OpenTuring.SetTheory.Supported.TowerChainPrefixSupports
public import OpenTuring.SetTheory.Supported.TowerChainMembership
public import OpenTuring.SetTheory.Supported.TowerPrefixSupportBounds

/-! The actual least-support and bad-path context of a four-level frame.
A context is the represented pair of a descending four-level sequence
and an object at its third level. All selections and actions are uniform
functions of that context. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.FourLevelFrame
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def height (context : V) : V := znth (kpair.π₁ context) 0

theorem height_defined : ℒₛₑₜ-function₁[V] (height : V → V) := by
  unfold height
  definability

noncomputable def memberAction (context graph object : V) : V :=
  chainAction ladder top (kpair.π₁ context) 3 graph object

noncomputable def setAction (context graph object : V) : V :=
  chainAction ladder top (kpair.π₁ context) 2 graph object

theorem memberAction_defined : ℒₛₑₜ-function₃[V] (memberAction ladder top) :=
  Language.DefinableFunction₄.comp (hF := chainAction_uniform_defined ladder top)
    (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction.const 3) (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 2)

theorem setAction_defined : ℒₛₑₜ-function₃[V] (setAction ladder top) :=
  Language.DefinableFunction₄.comp (hF := chainAction_uniform_defined ladder top)
    (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction.const 2) (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 2)

noncomputable def members (context : V) : V :=
  objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
    (kpair.π₂ context) (znth (kpair.π₁ context) 3)

theorem members_defined : ℒₛₑₜ-function₁[V] (members ladder top) :=
  Language.DefinableFunction₅.comp (hF := objectExtension_defines.to_definable)
    (Language.DefinableFunction.const (pool ladder top)) (Language.DefinableFunction.const (books ladder top))
    (Language.DefinableFunction.const (decoders ladder top)) (by definability) (by definability)

noncomputable def base (context : V) : V :=
  contextSupport order (pool ladder top) (books ladder top) height (setAction ladder top)
    (setAction_defined ladder top) context (kpair.π₂ context)

theorem base_defined : ℒₛₑₜ-function₁[V] (base ladder top) :=
  Language.DefinableFunction₂.comp
    (hF := contextSupport_defined order (pool ladder top) (books ladder top) height_defined (setAction_defined ladder top))
    (Language.DefinableFunction.projection 0) (by definability)

noncomputable def paths (context : V) : V :=
  BadSupport.paths order (pool ladder top) (books ladder top) height (members ladder top)
    (base ladder top) (memberAction ladder top) height_defined (members_defined ladder top)
    (base_defined ladder top) (memberAction_defined ladder top) context

theorem paths_defined : ℒₛₑₜ-function₁[V] (paths ladder top) :=
  BadSupport.paths_defined order (pool ladder top) (books ladder top) height (members ladder top)
    (base ladder top) (memberAction ladder top) height_defined (members_defined ladder top)
    (base_defined ladder top) (memberAction_defined ladder top)

structure Valid (context : V) : Prop where
  chain : LevelChain (pool ladder top) (kpair.π₁ context) 3
  bounded : ∀ i ∈ succ (3 : V), znth (kpair.π₁ context) i ∈ succ (top : V)
  proper : ∀ i ∈ succ (3 : V), znth (kpair.π₁ context) i ≠ 0
  objectType : kpair.π₂ context ∈ value (types ladder top) (znth (kpair.π₁ context) 2)

private theorem index_zero : (0 : V) ∈ succ (3 : V) := ofNat_mem_of_lt (by decide : 0 < 4)
private theorem index_two : (2 : V) ∈ succ (3 : V) := ofNat_mem_of_lt (by decide : 2 < 4)
private theorem index_three : (3 : V) ∈ succ (3 : V) := mem_succ_self _

theorem Valid.members_typed {context : V} (valid : Valid ladder top context) :
    members ladder top context ⊆ value (types ladder top) (znth (kpair.π₁ context) 3) :=
  extension_typed ladder top (valid.bounded 2 index_two) (valid.proper 2 index_two)
    (valid.proper 3 index_three) (valid.chain.descends 2 (mem_succ_self (2 : V))) valid.objectType

theorem Valid.base_spec {context : V} (valid : Valid ladder top context) :
    ClosedFiniteSupport (pool ladder top) (books ladder top) (height context)
      (fun graph => setAction ladder top context graph (kpair.π₂ context) = kpair.π₂ context)
      (base ladder top context) :=
  contextSupport_spec order (pool ladder top) (books ladder top) height (setAction_defined ladder top)
    (chain_least_support_exists_at ladder top valid.chain index_two (valid.bounded 2 index_two)
      (valid.proper 2 index_two) valid.objectType)

theorem Valid.individual {context : V} (valid : Valid ladder top context) :
    ∀ object ∈ members ladder top context, ∃ support,
      ClosedFiniteSupport (pool ladder top) (books ladder top) (height context)
        (fun graph => memberAction ladder top context graph object = object) support ∧
      ∀ other, ClosedFiniteSupport (pool ladder top) (books ladder top) (height context)
        (fun graph => memberAction ladder top context graph object = object) other → support ⊆ other :=
  fun object member => chain_least_support_exists_at ladder top valid.chain index_three
    (valid.bounded 3 index_three) (valid.proper 3 index_three) (valid.members_typed ladder top object member)

theorem Valid.paths_finite {context : V} (valid : Valid ladder top context) :
    InternallyFinite (paths ladder top context) :=
  BadSupport.paths_finite order (pool ladder top) (books ladder top) height (members ladder top)
    (base ladder top) (memberAction ladder top) height_defined (members_defined ladder top)
    (base_defined ladder top) (memberAction_defined ladder top) (valid.individual ladder top)

theorem Valid.set_support {context : V} (valid : Valid ladder top context) :
    ∀ graph ∈ automorphisms (pool ladder top) (books ladder top) (height context),
      Fixes graph (base ladder top context) → ∀ object ∈ members ladder top context,
        memberAction ladder top context graph object ∈ members ladder top context :=
  chain_supported_members ladder top valid.chain index_three index_two rfl
    (valid.bounded 3 index_three) (valid.bounded 2 index_two)
    (valid.proper 3 index_three) (valid.proper 2 index_two) valid.objectType
    (valid.base_spec ladder top).2.2

theorem Valid.rigid_all {context frame marker : V} (valid : Valid ladder top context)
    (frameClosed : ClosedTokens (pool ladder top) (books ladder top) (height context) frame)
    (frameFinite : InternallyFinite frame)
    (markedSupports : ∀ object ∈ members ladder top context, ∃ marked,
      ClosedTokens (pool ladder top) (books ladder top) (height context) marked ∧ InternallyFinite marked ∧
      (∀ token ∈ marked, marker ∈ tokenPath token) ∧
      Supports (automorphisms (pool ladder top) (books ladder top) (height context))
        (fun graph => memberAction ladder top context graph object = object) (frame ∪ marked))
    (absent : marker ∉ paths ladder top context) :
    ∀ object ∈ members ladder top context,
      Supports (automorphisms (pool ladder top) (books ladder top) (height context))
        (fun graph => memberAction ladder top context graph object = object) (base ladder top context) :=
  BadSupport.rigid_all order (pool ladder top) (books ladder top) height (members ladder top)
    (base ladder top) (memberAction ladder top) height_defined (members_defined ladder top)
    (base_defined ladder top) (memberAction_defined ladder top) (ladder.closed top)
    (valid.chain.indices 0 index_zero).2
    (chain_group_action_at ladder top valid.chain index_three (valid.bounded 3 index_three) (valid.proper 3 index_three))
    (valid.members_typed ladder top) (valid.base_spec ladder top).1 (valid.base_spec ladder top).2.1
    (valid.set_support ladder top) frameClosed frameFinite markedSupports (valid.individual ladder top) absent

end OpenTuring.SetTheory.Supported.Tower.FourLevelFrame
