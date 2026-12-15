module
public import OpenTuring.SetTheory.Supported.FourLevelRigidityBounds
public import OpenTuring.SetTheory.Supported.FourLevelFrameCoding
public import OpenTuring.SetTheory.Supported.RigidityCommonSupports

/-! The local four-level frame is exactly the initial restriction of
the long descending chain used for rigidity. This bridge identifies its
actions, extension and selected bad-path context without replacing a
composed derivative by a direct derivative. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem LevelChain.prefix_vector {pool levels count : V} (chain : LevelChain pool levels count)
    {n : Nat} (inside : (n : V) ∈ succ count) :
    levels ↾ (succ (n : V)) = vecToSeq (fun i : Fin (n+1) => znth levels (i.val : V)) := by
  have short := chain.prefix inside
  have vector := vecToSeq_seq (fun i : Fin (n+1) => znth levels (i.val : V))
  have sizes : lh (levels ↾ (succ (n : V))) = lh (vecToSeq (fun i : Fin (n+1) => znth levels (i.val : V))) := by
    rw [short.length,lh_vecToSeq,num_succ_def]
  apply short.sequence.lh_ext vector sizes
  intro i x y first second
  have iIn : i ∈ succ (n : V) := short.length ▸ short.sequence.lt_lh_of_mem first
  obtain ⟨index,rfl⟩ := mem_ofNat_iff.mp (show i ∈ ((n+1 : Nat) : V) from iIn)
  have original := chain.prefix_value inside iIn
  have encoded := vector_level_read (fun i : Fin (n+1) => znth levels (i.val : V)) index
  exact (short.sequence.znth_eq_of_mem first).symm.trans
    (original.trans (encoded.symm.trans (vector.znth_eq_of_mem second)))

namespace Tower.FourLevelFrame
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def prefixContext (levels object : V) : V := ⟨levels ↾ (succ (3 : V)),object⟩ₖ

theorem prefixContext_defined : ℒₛₑₜ-function₂[V] (prefixContext : V → V → V) := by
  unfold prefixContext
  definability

theorem prefixContext_height {levels count object : V}
    (chain : LevelChain (pool ladder top) levels count) (inside : (3 : V) ∈ succ count) :
    height (prefixContext levels object) = znth levels 0 := by
  unfold height prefixContext
  rw [kpair.π₁_kpair]
  exact chain.prefix_value inside (ofNat_mem_of_lt (by decide : 0 < 4))

theorem prefixContext_members {levels count object : V}
    (chain : LevelChain (pool ladder top) levels count) (inside : (3 : V) ∈ succ count) :
    members ladder top (prefixContext levels object) =
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object (znth levels 3) := by
  unfold members prefixContext
  rw [kpair.π₁_kpair,kpair.π₂_kpair,chain.prefix_value inside (mem_succ_self (3 : V))]

theorem prefixContext_action {levels count object : V}
    (chain : LevelChain (pool ladder top) levels count) (inside : (3 : V) ∈ succ count)
    (graph member : V) :
    memberAction ladder top (prefixContext levels object) graph member = chainAction ladder top levels 3 graph member := by
  unfold memberAction prefixContext
  rw [kpair.π₁_kpair]
  exact chainAction_prefix ladder top chain inside graph member

theorem prefixContext_valid {levels count object : V}
    (chain : LevelChain (pool ladder top) levels count) (inside : (3 : V) ∈ succ count)
    (bounded : ∀ i ∈ succ (3 : V), znth levels i ∈ succ (top : V))
    (proper : ∀ i ∈ succ (3 : V), znth levels i ≠ 0)
    (typed : object ∈ value (types ladder top) (znth levels 2)) :
    Valid ladder top (prefixContext levels object) := by
  refine ⟨by simpa only [prefixContext,kpair.π₁_kpair] using chain.prefix inside,?_,?_,?_⟩
  · intro i member
    simpa only [prefixContext,kpair.π₁_kpair,chain.prefix_value inside member] using bounded i member
  · intro i member
    simpa only [prefixContext,kpair.π₁_kpair,chain.prefix_value inside member] using proper i member
  · rw [prefixContext,kpair.π₁_kpair,kpair.π₂_kpair]
    have read : znth (levels ↾ (succ (3 : V))) (2 : V) = znth levels (2 : V) :=
      chain.prefix_value inside (ofNat_mem_of_lt (by decide : 2 < 4))
    rw [read]
    exact typed

theorem prefixContext_eq_encode {levels count object : V}
    (chain : LevelChain (pool ladder top) levels count) (inside : (3 : V) ∈ succ count) :
    prefixContext levels object = encode (fun i : Fin 4 => znth levels (i.val : V)) object := by
  unfold prefixContext encode
  exact congrArg (fun sequence : V => (⟨sequence,object⟩ₖ : V)) (chain.prefix_vector (n := 3) inside)

theorem prefix_rigid_of_marked {levels count object frame marker : V}
    (chain : LevelChain (pool ladder top) levels count) (inside : (3 : V) ∈ succ count)
    (bounded : ∀ i ∈ succ (3 : V), znth levels i ∈ succ (top : V))
    (proper : ∀ i ∈ succ (3 : V), znth levels i ≠ 0)
    (typed : object ∈ value (types ladder top) (znth levels 2))
    (frameClosed : ClosedTokens (pool ladder top) (books ladder top) (znth levels 0) frame)
    (frameFinite : InternallyFinite frame)
    (markedSupports : ∀ member ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object (znth levels 3),
      ∃ marked, MarkedFiniteSupport (pool ladder top) (books ladder top) (znth levels 0) marker marked ∧
        Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
          (fun graph => chainAction ladder top levels 3 graph member = member) (frame ∪ marked))
    (absent : marker ∉ paths ladder top (prefixContext levels object)) :
    ∀ member ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object (znth levels 3),
      Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
        (fun graph => chainAction ladder top levels 3 graph member = member)
        (base ladder top (prefixContext levels object)) := by
  have valid := prefixContext_valid ladder top chain inside bounded proper typed
  have rigidity := valid.rigid_all ladder top
    (by simpa only [prefixContext_height ladder top chain inside] using frameClosed) frameFinite
    (by
      intro member memberIn
      rw [prefixContext_members ladder top chain inside] at memberIn
      obtain ⟨marked,properties,supported⟩ := markedSupports member memberIn
      refine ⟨marked,?_,properties.2.1,(fun token member => (properties.2.2 token member).1),?_⟩
      · simpa only [prefixContext_height ladder top chain inside] using properties.1
      · simpa only [prefixContext_height ladder top chain inside,prefixContext_action ladder top chain inside] using supported)
    absent
  simpa only [prefixContext_members ladder top chain inside,prefixContext_height ladder top chain inside,
    prefixContext_action ladder top chain inside] using rigidity

theorem prefix_cardLE_of_marked {levels count object frame marker : V}
    (chain : LevelChain (pool ladder top) levels count) (inside : (3 : V) ∈ succ count)
    (bounded : ∀ i ∈ succ (3 : V), znth levels i ∈ succ (top : V))
    (proper : ∀ i ∈ succ (3 : V), znth levels i ≠ 0)
    (typed : object ∈ value (types ladder top) (znth levels 2))
    (frameClosed : ClosedTokens (pool ladder top) (books ladder top) (znth levels 0) frame)
    (frameFinite : InternallyFinite frame)
    (markedSupports : ∀ member ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object (znth levels 3),
      ∃ marked, MarkedFiniteSupport (pool ladder top) (books ladder top) (znth levels 0) marker marked ∧
        Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
          (fun graph => chainAction ladder top levels 3 graph member = member) (frame ∪ marked))
    (absent : marker ∉ paths ladder top (prefixContext levels object)) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object (znth levels 3) ≤#
      ladder.level (succ (znth levels 0)) := by
  have valid := prefixContext_valid ladder top chain inside bounded proper typed
  have rigid := prefix_rigid_of_marked ladder top chain inside bounded proper typed frameClosed frameFinite markedSupports absent
  have bound := valid.cardLE_of_rigid ladder top (by
    simpa only [prefixContext_members ladder top chain inside,prefixContext_height ladder top chain inside,
      prefixContext_action ladder top chain inside] using rigid)
  simpa only [prefixContext_members ladder top chain inside,prefixContext_height ladder top chain inside] using bound

end Tower.FourLevelFrame
end OpenTuring.SetTheory.Supported
