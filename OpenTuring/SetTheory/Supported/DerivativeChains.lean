module
public import OpenTuring.SetTheory.Supported.DerivativeOperations
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec

/-! Internally finite derivative chains. Both the derivative iteration and
the lifted support are represented in the host. Induction is on the host's
natural-number domain, so the chain length need not be externally standard.
-/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def derivativeIterationBlueprint : NaturalNumberRec.Blueprint 3 where
  zero := “out pool levels graph. out = graph”
  succ := f“out previous index pool levels graph. out = !derivativeDef pool
    (!znth.dfn levels (!succ.dfn index)) (!znth.dfn levels index) previous”

def derivativeChainDef : SetTheorySemisentence 5 :=
  “out pool levels graph count. !derivativeIterationBlueprint.resultDef out count pool levels graph”

def liftChainTokenDef : SetTheorySemisentence 4 :=
  f“out levels count token. out = !mergeTokenDef (!image.dfn levels count) token”

def liftChainSupportDef : SetTheorySemisentence 5 :=
  f“out pool levels count points. out = !image.dfn
    (!coordinateMapDef pool (!znth.dfn levels count) (!image.dfn levels count)) points”

def levelChainDef : SetTheorySemisentence 3 :=
  f“pool levels count. !seq.dfn levels ∧ !lh.dfn levels = !succ.dfn count ∧
    (∃ omega, !isω omega ∧ count ∈ omega) ∧
    (∀ i ∈ !succ.dfn count, !IsOrdinal.dfn (!znth.dfn levels i) ∧ !znth.dfn levels i ∈ pool) ∧
    (∀ i ∈ count, !znth.dfn levels (!succ.dfn i) ∈ !znth.dfn levels i)”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def derivativeIteration : NaturalNumberRec.Construction V derivativeIterationBlueprint where
  zero parameters := parameters 2
  succ parameters index previous := derivative (parameters 0)
    (znth (parameters 1) (SetTheory.succ index)) (znth (parameters 1) index) previous
  zero_defined := .mk fun v => by simp [derivativeIterationBlueprint]
  succ_defined := .mk fun v => by
    simp [derivativeIterationBlueprint,derivative_defines.iff,znth.defined.iff,succ.defined.iff]

noncomputable def derivativeChain (pool levels graph count : V) : V :=
  derivativeIteration.result ![pool,levels,graph] count

theorem derivativeChain_defines :
    ℒₛₑₜ-function₄[V] (derivativeChain : V → V → V → V → V) via derivativeChainDef :=
  .mk fun v => by
    simp [derivativeChainDef,derivativeChain,derivativeIteration.result_defined.iff,
      Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

@[definability] theorem derivativeChain_parameter_defined (pool levels graph : V) :
    ℒₛₑₜ-function₁[V] (derivativeChain pool levels graph) :=
  Language.DefinableFunction₄.comp (F := derivativeChain) (hF := derivativeChain_defines.to_definable)
    (Language.DefinableFunction.const pool) (Language.DefinableFunction.const levels)
    (Language.DefinableFunction.const graph) (Language.DefinableFunction.projection 0)

@[simp] theorem derivativeChain_zero (pool levels graph : V) : derivativeChain pool levels graph 0 = graph := by
  simp [derivativeChain,derivativeIteration]

theorem derivativeChain_succ (pool levels graph : V) {count : V} (natural : count ∈ (ω : V)) :
    derivativeChain pool levels graph (SetTheory.succ count) =
      derivative pool (znth levels (SetTheory.succ count)) (znth levels count)
        (derivativeChain pool levels graph count) := by
  unfold derivativeChain
  rw [derivativeIteration.result_succ _ natural]
  rfl

/-- A descending chain includes its initial and final levels. -/
structure LevelChain (pool levels count : V) : Prop where
  sequence : Seq levels
  length : lh levels = SetTheory.succ count
  natural : count ∈ (ω : V)
  indices : ∀ i ∈ SetTheory.succ count, IsOrdinal (znth levels i) ∧ znth levels i ∈ pool
  descends : ∀ i ∈ count, znth levels (SetTheory.succ i) ∈ znth levels i

theorem levelChain_iff (pool levels count : V) : LevelChain pool levels count ↔
    Seq levels ∧ lh levels = SetTheory.succ count ∧ count ∈ (ω : V) ∧
      (∀ i ∈ SetTheory.succ count, IsOrdinal (znth levels i) ∧ znth levels i ∈ pool) ∧
      (∀ i ∈ count, znth levels (SetTheory.succ i) ∈ znth levels i) :=
  ⟨fun h => ⟨h.sequence,h.length,h.natural,h.indices,h.descends⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩

theorem levelChain_defines :
    ℒₛₑₜ-relation₃[V] (LevelChain : V → V → V → Prop) via levelChainDef :=
  .mk fun v => by
    simp [levelChainDef,seq.defined.iff,lh.defined.iff,succ.defined.iff,ω.defined.iff,
      IsOrdinal.defined.iff,znth.defined.iff,levelChain_iff]

theorem LevelChain.index_previous {pool levels count i : V} (chain : LevelChain pool levels count)
    (next : SetTheory.succ i ∈ SetTheory.succ count) : i ∈ count := by
  rcases mem_succ_iff.mp next with same | inside
  · exact same ▸ mem_succ_self i
  · exact (IsTransitive.nat chain.natural).transitive _ inside _ (mem_succ_self i)

noncomputable def liftChainToken (levels count token : V) : V :=
  mergeToken (image levels count) token

theorem liftChainToken_defines :
    ℒₛₑₜ-function₃[V] (liftChainToken : V → V → V → V) via liftChainTokenDef :=
  .mk fun v => by simp [liftChainTokenDef,image.defined.iff,mergeToken_defines.iff,liftChainToken]

theorem chainPrefix_zero (levels : V) : image levels (0 : V) = ∅ := by
  apply mem_ext_iff.mpr
  intro token
  simp [mem_relationImage,zero_def]

theorem chainPrefix_succ {levels i : V} (sequence : Seq levels) (member : i ∈ lh levels) :
    image levels (SetTheory.succ i) = insert (znth levels i) (image levels i) := by
  apply mem_ext_iff.mpr
  intro token
  simp only [mem_relationImage,mem_succ_iff,mem_insert]
  constructor
  · rintro ⟨j,rfl | earlier,edge⟩
    · exact Or.inl (sequence.znth_eq_of_mem edge).symm
    · exact Or.inr ⟨j,earlier,edge⟩
  · rintro (rfl | ⟨j,earlier,edge⟩)
    · exact ⟨i,Or.inl rfl,sequence.znth member⟩
    · exact ⟨j,Or.inr earlier,edge⟩

theorem liftChainToken_zero {pool old token : V} (levels : V) (typed : TokenAt pool old token) :
    liftChainToken levels 0 token = token := by
  rw [liftChainToken,chainPrefix_zero]
  simpa only [mergeToken,union_empty] using typed.1.symm

theorem liftChainToken_succ {levels i : V} (sequence : Seq levels) (member : i ∈ lh levels) (token : V) :
    liftChainToken levels (SetTheory.succ i) token =
      liftChainToken levels i (raiseToken token (znth levels i)) := by
  rw [liftChainToken,chainPrefix_succ sequence member]
  simp only [liftChainToken,mergeToken,raiseToken_vertex,raiseToken_path]
  apply congrArg (kpair (tokenVertex token))
  apply mem_ext_iff.mpr
  intro x
  simp only [mem_union_iff,mem_insert]
  tauto

theorem LevelChain.derivative_automorphism {order : DefinableGlobalWellOrder V}
    {pool books levels count graph : V} (chain : LevelChain pool levels count)
    (closed : ClosedPool order pool) (initial : Automorphism pool books (znth levels 0) graph) :
    ∀ i ∈ SetTheory.succ count,
      Automorphism pool books (znth levels i) (derivativeChain pool levels graph i) := by
  let _ := derivativeChain_parameter_defined pool levels graph
  let _ : ℒₛₑₜ-relation₄[V] (Automorphism : V → V → V → V → Prop) := automorphism_defines.to_definable
  have all : ∀ i ∈ (ω : V), i ∈ SetTheory.succ count →
      Automorphism pool books (znth levels i) (derivativeChain pool levels graph i) := by
    apply naturalNumber_induction
    · definability
    · intro _
      simpa only [derivativeChain_zero] using initial
    · intro i natural previous next
      have inside := chain.index_previous next
      have oldIn := mem_succ_iff.mpr (Or.inr inside)
      have oldLevel := chain.indices i oldIn
      rw [derivativeChain_succ pool levels graph natural]
      exact (previous oldIn).derivative closed oldLevel.2 oldLevel.1 (chain.descends i inside)
  intro i inside
  exact all i (IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ inside) inside

/-- Every derivative edge is exactly a parent edge between the same tokens
raised through the represented prefix of the level chain. -/
theorem LevelChain.readback {order : DefinableGlobalWellOrder V}
    {pool levels count : V} (chain : LevelChain pool levels count) (closed : ClosedPool order pool)
    (graph : V) : ∀ i ∈ SetTheory.succ count,
      (∀ token, TokenAt pool (znth levels i) token →
        TokenAt pool (znth levels 0) (liftChainToken levels i token)) ∧
      (∀ source target, TokenAt pool (znth levels i) source → TokenAt pool (znth levels i) target →
        ((⟨source,target⟩ₖ : V) ∈ derivativeChain pool levels graph i ↔
          (⟨liftChainToken levels i source,liftChainToken levels i target⟩ₖ : V) ∈ graph)) := by
  let _ := derivativeChain_parameter_defined pool levels graph
  let _ : ℒₛₑₜ-function₃[V] (liftChainToken : V → V → V → V) := liftChainToken_defines.to_definable
  let _ := tokenAt_defined (V := V)
  have all : ∀ i ∈ (ω : V), i ∈ SetTheory.succ count →
      (∀ token, TokenAt pool (znth levels i) token →
        TokenAt pool (znth levels 0) (liftChainToken levels i token)) ∧
      (∀ source target, TokenAt pool (znth levels i) source → TokenAt pool (znth levels i) target →
        ((⟨source,target⟩ₖ : V) ∈ derivativeChain pool levels graph i ↔
          (⟨liftChainToken levels i source,liftChainToken levels i target⟩ₖ : V) ∈ graph)) := by
    apply naturalNumber_induction
    · definability
    · intro _
      refine ⟨?_,?_⟩
      · intro token typed
        simpa only [liftChainToken_zero levels typed] using typed
      · intro source target sourceTyped targetTyped
        simp only [derivativeChain_zero,liftChainToken_zero levels sourceTyped,liftChainToken_zero levels targetTyped]
    · intro i natural previous next
      have inside := chain.index_previous next
      have oldIn := mem_succ_iff.mpr (Or.inr inside)
      have oldLevel := chain.indices i oldIn
      have prefixMember := chain.length.symm ▸ oldIn
      have before := previous oldIn
      have raised {token : V} (typed : TokenAt pool (znth levels (SetTheory.succ i)) token) :=
        raiseToken_typed closed typed oldLevel.1 (chain.descends i inside) oldLevel.2
      refine ⟨?_,?_⟩
      · intro token typed
        rw [liftChainToken_succ chain.sequence prefixMember]
        exact before.1 _ (raised typed)
      · intro source target sourceTyped targetTyped
        rw [derivativeChain_succ pool levels graph natural,
          derivative_readback sourceTyped targetTyped,
          before.2 _ _ (raised sourceTyped) (raised targetTyped),
          liftChainToken_succ chain.sequence prefixMember source,
          liftChainToken_succ chain.sequence prefixMember target]
  intro i inside
  exact all i (IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ inside) inside

noncomputable def liftChainSupport (pool levels count points : V) : V :=
  image (coordinateMap pool (znth levels count) (image levels count)) points

theorem liftChainSupport_defines :
    ℒₛₑₜ-function₄[V] (liftChainSupport : V → V → V → V → V) via liftChainSupportDef :=
  .mk fun v => by
    simp [liftChainSupportDef,image.defined.iff,coordinateMap_defines.iff,znth.defined.iff,liftChainSupport]

theorem liftChainSupport_member (pool levels count points target : V) :
    target ∈ liftChainSupport pool levels count points ↔
      ∃ source ∈ points, TokenAt pool (znth levels count) source ∧
        target = liftChainToken levels count source := by
  simp only [liftChainSupport,mem_relationImage,coordinateMap,parameterGraph_apply,mem_tokens,liftChainToken]

theorem LevelChain.lift_map_function {order : DefinableGlobalWellOrder V} {pool levels count : V}
    (chain : LevelChain pool levels count) (closed : ClosedPool order pool) :
    coordinateMap pool (znth levels count) (image levels count) ∈
      tokens pool (znth levels 0) ^ tokens pool (znth levels count) := by
  apply parameterGraph_function
  intro token member
  exact (mem_tokens ..).mpr
    ((chain.readback closed (0 : V) count (mem_succ_self count)).1 token ((mem_tokens ..).mp member))

theorem LevelChain.lift_typed {order : DefinableGlobalWellOrder V} {pool levels count points : V}
    (chain : LevelChain pool levels count) (closed : ClosedPool order pool) :
    liftChainSupport pool levels count points ⊆ tokens pool (znth levels 0) := by
  intro token member
  obtain ⟨source,_,typed,rfl⟩ := (liftChainSupport_member ..).mp member
  exact (mem_tokens ..).mpr ((chain.readback closed (0 : V) count (mem_succ_self count)).1 source typed)

theorem LevelChain.lift_finite {order : DefinableGlobalWellOrder V} {pool levels count points : V}
    (chain : LevelChain pool levels count) (closed : ClosedPool order pool)
    (finite : InternallyFinite points) (typed : points ⊆ tokens pool (znth levels count)) :
    InternallyFinite (liftChainSupport pool levels count points) :=
  finite.function_range (restrict_function (chain.lift_map_function closed) typed)

theorem LevelChain.fixes_iff {order : DefinableGlobalWellOrder V} {pool levels count graph points : V}
    (chain : LevelChain pool levels count) (closed : ClosedPool order pool)
    (typed : points ⊆ tokens pool (znth levels count)) :
    Fixes (derivativeChain pool levels graph count) points ↔
      Fixes graph (liftChainSupport pool levels count points) := by
  have reading := (chain.readback closed graph count (mem_succ_self count)).2
  constructor
  · intro fixed target member
    obtain ⟨source,sourceIn,sourceTyped,rfl⟩ := (liftChainSupport_member ..).mp member
    exact (reading source source sourceTyped sourceTyped).mp (fixed source sourceIn)
  · intro fixed source member
    have sourceTyped := (mem_tokens ..).mp (typed source member)
    apply (reading source source sourceTyped sourceTyped).mpr
    exact fixed _ ((liftChainSupport_member ..).mpr ⟨source,member,sourceTyped,rfl⟩)

theorem LevelChain.supports_lift {order : DefinableGlobalWellOrder V}
    {pool books levels count points : V} {H : V → Prop} (chain : LevelChain pool levels count)
    (closed : ClosedPool order pool) (typed : points ⊆ tokens pool (znth levels count))
    (support : Supports (automorphisms pool books (znth levels count)) H points) :
    Supports (automorphisms pool books (znth levels 0))
      (fun graph => H (derivativeChain pool levels graph count))
      (liftChainSupport pool levels count points) := by
  intro graph member fixed
  have auto := (mem_automorphisms ..).mp member
  exact support _ ((mem_automorphisms ..).mpr
    (chain.derivative_automorphism closed auto count (mem_succ_self count)))
    ((chain.fixes_iff closed typed).mpr fixed)

end OpenTuring.SetTheory.Supported
