module
public import OpenTuring.SetTheory.Recursion.FiniteTupleClosure
public import OpenTuring.SetTheory.Recursion.FoundationIteration
public import OpenTuring.SetTheory.Order.FinitePowers

/-! An internally represented hull closed under a set of finitary
operations.  Its cardinal bound is obtained from an actual omega-chain. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem tupleUniverse_mono {A B : V} (included : A ⊆ B) : tupleUniverse A ⊆ tupleUniverse B := by
  intro tuple formed
  obtain ⟨sequence, finite, entries⟩ := (mem_tupleUniverse A tuple).mp formed
  exact (mem_tupleUniverse B tuple).mpr ⟨sequence, finite, subset_trans entries included⟩

noncomputable def finitaryStep (labels : V) (operation : V → V)
    (defined : ℒₛₑₜ-function₁[V] operation) (source : V) : V :=
  source ∪ repl operation defined (labels ×ˢ tupleUniverse source)

theorem mem_finitaryStep (labels : V) (operation : V → V)
    (defined : ℒₛₑₜ-function₁[V] operation) (source x : V) :
    x ∈ finitaryStep labels operation defined source ↔
      x ∈ source ∨ ∃ label ∈ labels, ∃ args ∈ tupleUniverse source,
        x = operation (⟨label, args⟩ₖ : V) := by
  rw [finitaryStep, mem_union_iff, repl_spec]
  apply or_congr_right
  constructor
  · rintro ⟨pair, inside, rfl⟩
    obtain ⟨label, labelIn, args, argsIn, rfl⟩ := mem_prod_iff.mp inside
    exact ⟨label, labelIn, args, argsIn, rfl⟩
  · rintro ⟨label, labelIn, args, argsIn, rfl⟩
    exact ⟨⟨label, args⟩ₖ, mem_prod_iff.mpr ⟨label, labelIn, args, argsIn, rfl⟩, rfl⟩

theorem finitaryStep_defined (labels : V) (operation : V → V)
    (defined : ℒₛₑₜ-function₁[V] operation) :
    ℒₛₑₜ-function₁[V] (finitaryStep labels operation defined) := by
  let tupleDef := (tupleUniverseValue_defines (V := V)).to_definable
  let R (out source : V) := ∀ x, x ∈ out ↔ x ∈ source ∨
    ∃ label ∈ labels, ∃ args ∈ tupleUniverse source, x = operation (⟨label, args⟩ₖ : V)
  have relation : ℒₛₑₜ-relation[V] R := by unfold R; definability
  exact relation.of_iff fun v => by
    change v 0 = finitaryStep labels operation defined (v 1) ↔ _
    rw [mem_ext_iff]
    simp only [mem_finitaryStep, R]

theorem subset_finitaryStep (labels : V) (operation : V → V)
    (defined : ℒₛₑₜ-function₁[V] operation) (source : V) :
    source ⊆ finitaryStep labels operation defined source :=
  fun x hx => (mem_finitaryStep labels operation defined source x).mpr (.inl hx)

theorem finitaryStep_bounded {labels source ambient : V} (operation : V → V)
    (defined : ℒₛₑₜ-function₁[V] operation) (included : source ⊆ ambient)
    (closed : ∀ label ∈ labels, ∀ args ∈ tupleUniverse ambient,
      operation (⟨label, args⟩ₖ : V) ∈ ambient) :
    finitaryStep labels operation defined source ⊆ ambient := by
  intro x hx
  rcases (mem_finitaryStep labels operation defined source x).mp hx with old | fresh
  · exact included x old
  · obtain ⟨label, labelIn, args, argsIn, rfl⟩ := fresh
    exact closed label labelIn args (tupleUniverse_mono included args argsIn)

theorem finitaryStep_cardLE (order : DefinableGlobalWellOrder V) {labels source k : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k)
    (operation : V → V) (defined : ℒₛₑₜ-function₁[V] operation)
    (labelsBound : labels ≤# k) (sourceBound : source ≤# k) :
    finitaryStep labels operation defined source ≤# k := by
  have tupleBound := order.tupleUniverse_of_cardLE ordinal infinite sourceBound
  have inputs := (cardLE_prod labelsBound tupleBound).trans (infinite_ordinal_square ordinal infinite).le
  exact order.binaryUnion_cardLE ordinal infinite sourceBound
    ((order.repl_cardLE operation defined _).trans inputs)

/-- The least represented closure under a set of finitary operations.
No previously closed ambient set is required. -/
theorem least_finitary_hull_exists (order : DefinableGlobalWellOrder V)
    {labels seed k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k)
    (operation : V → V) (defined : ℒₛₑₜ-function₁[V] operation)
    (labelsBound : labels ≤# k) (seedBound : seed ≤# k) :
    ∃ hull, seed ⊆ hull ∧ hull ≤# k ∧
      (∀ label ∈ labels, ∀ args ∈ tupleUniverse hull,
        operation (⟨label, args⟩ₖ : V) ∈ hull) ∧
      ∀ ambient, seed ⊆ ambient →
        (∀ label ∈ labels, ∀ args ∈ tupleUniverse ambient,
          operation (⟨label, args⟩ₖ : V) ∈ ambient) → hull ⊆ ambient := by
  let step := finitaryStep labels operation defined
  have stepDef := finitaryStep_defined labels operation defined
  obtain ⟨stages, stagesDef, starts, advances⟩ := definable_iteration seed step stepDef
  have stageBound : ∀ n ∈ (ω : V), stages n ≤# k := by
    apply naturalNumber_induction (fun n => stages n ≤# k) (by definability)
    · simpa only [starts] using seedBound
    · intro n _ previous
      rw [advances n ‹n ∈ (ω : V)›]
      exact finitaryStep_cardLE order ordinal infinite operation defined labelsBound previous
  have increasing : ∀ n ∈ (ω : V), stages n ⊆ stages (SetTheory.succ n) := by
    intro n natural
    rw [advances n natural]
    exact subset_finitaryStep labels operation defined (stages n)
  let hull := chainUnion stages stagesDef
  have hullBound : hull ≤# k := by
    apply order.union_cardLE ordinal infinite
    · exact (order.repl_cardLE stages stagesDef (ω : V)).trans (cardLE_of_subset infinite)
    · intro level present
      obtain ⟨n, natural, rfl⟩ := (repl_spec _).mp present
      exact stageBound n natural
  refine ⟨hull, ?_, hullBound, ?_, ?_⟩
  · intro x hx
    exact (mem_chainUnion stages stagesDef x).mpr ⟨0, zero_mem_ω, starts.symm ▸ hx⟩
  · intro label labelIn args argsIn
    obtain ⟨n, natural, bounded⟩ := tuple_in_one_stage stages stagesDef increasing argsIn
    have next : operation (⟨label, args⟩ₖ : V) ∈ step (stages n) :=
      (mem_finitaryStep labels operation defined (stages n) _).mpr
        (.inr ⟨label, labelIn, args, bounded, rfl⟩)
    exact (mem_chainUnion stages stagesDef _).mpr
      ⟨SetTheory.succ n, ω_succ_closed natural, (advances n natural).symm ▸ next⟩
  · intro ambient seedIn ambientClosed
    have each : ∀ n ∈ (ω : V), stages n ⊆ ambient := by
      apply naturalNumber_induction (fun n => stages n ⊆ ambient) (by definability)
      · simpa only [starts] using seedIn
      · intro n natural previous
        rw [advances n natural]
        exact finitaryStep_bounded operation defined previous ambientClosed
    intro x hx
    obtain ⟨n, natural, inside⟩ := (mem_chainUnion stages stagesDef x).mp hx
    exact each n natural x inside

/-- Close a seed under all internally finite operation arguments without
increasing its displayed infinite cardinal bound. -/
theorem finitary_hull_exists (order : DefinableGlobalWellOrder V)
    {labels ambient seed k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k)
    (operation : V → V) (defined : ℒₛₑₜ-function₁[V] operation)
    (labelsBound : labels ≤# k) (seedBound : seed ≤# k) (seedIn : seed ⊆ ambient)
    (ambientClosed : ∀ label ∈ labels, ∀ args ∈ tupleUniverse ambient,
      operation (⟨label, args⟩ₖ : V) ∈ ambient) :
    ∃ hull, seed ⊆ hull ∧ hull ⊆ ambient ∧ hull ≤# k ∧
      ∀ label ∈ labels, ∀ args ∈ tupleUniverse hull,
        operation (⟨label, args⟩ₖ : V) ∈ hull := by
  obtain ⟨hull, seedSubset, small, closed, least⟩ :=
    least_finitary_hull_exists order ordinal infinite operation defined labelsBound seedBound
  exact ⟨hull, seedSubset, least ambient seedIn ambientClosed, small, closed⟩

end OpenTuring.SetTheory.Recursion
