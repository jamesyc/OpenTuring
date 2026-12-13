module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics
public import OpenTuring.SetTheory.Coding.FoundationFormulaEncoding

/-! Closure and monotonicity of the relative constructible stages. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem subset_defined_in_stage {S A : V} {n : Nat} (φ : SetTheorySemisentence (n + 1))
    (params : Fin n → StagePoint S) (sub : A ⊆ S)
    (reads : ∀ a : StagePoint S, a.val ∈ A ↔ φ.Evalb (Fin.cases a params)) :
    A ∈ definableSubsets S := by
  have empty : IsFormulaWord (∅ : V) := by simp [IsFormulaWord]
  obtain ⟨word, index, formula⟩ := encode_foundation_formula φ ∅ empty
  obtain ⟨args, values⟩ := matching_arguments_exist params
  have argsIn : args ∈ tupleUniverse S := (mem_tupleUniverse S args).mpr
    ⟨values.tuple.1, values.tuple.2.1.symm ▸ ofNat_mem_ω n, values.tuple.2.2⟩
  have arity : nodeArity word index = SetTheory.succ (lh args) := formula.arity.trans
    ((num_succ_def n).trans (congrArg SetTheory.succ values.tuple.2.1.symm))
  refine (mem_definableSubsets A S).mpr ⟨sub, word, formula.formed, index, formula.indexMem, args, argsIn, arity, ?_⟩
  intro a ha
  exact (reads ⟨a, ha⟩).trans (formula.evaluates (values.append ⟨a, ha⟩)).symm

/-- In a transitive stage, each element defines a subset using itself as
a parameter and the membership atom. -/
theorem stage_subset_definable {S : V} (transitive : IsTransitive S) : S ⊆ definableSubsets S := by
  intro x inside
  let x' : StagePoint S := ⟨x, inside⟩
  exact subset_defined_in_stage “x y. x ∈ y” (![x'] : Fin 1 → StagePoint S) (transitive.transitive x inside) fun _ => Iff.rfl

theorem definableSubsets_transitive {S : V} (transitive : IsTransitive S) : IsTransitive (definableSubsets S) := by
  constructor
  intro a ha x hx
  exact stage_subset_definable transitive x (((mem_definableSubsets a S).mp ha).1 x hx)

theorem stage_mem_definable (S : V) : S ∈ definableSubsets S := by
  let tautology : SetTheorySemisentence 1 := “x. x = x”
  exact subset_defined_in_stage tautology (![] : Fin 0 → StagePoint S) (subset_refl S) fun a => by
    simp [tautology, a.property]

private theorem stage_history (base : V) (α : Ordinal V) :
    ∃ f : V, Seq f ∧ lh f = (α : V) ∧
      (∀ β ∈ (α : V), znth f β = relativeConstructibleStage base β) ∧
      relativeConstructibleStage base (α : V) = UnionHierarchy.step definableSubsets (TransitiveClosure.transClosure ({base} : V)) f :=
  (UnionHierarchy.construction definableSubsets definableSubsets_defines).result_history
    ![TransitiveClosure.transClosure ({base} : V)] α

theorem stages_transitive (base : V) (α : Ordinal V) : IsTransitive (relativeConstructibleStage base (α : V)) := by
  let P (a : V) := IsTransitive (relativeConstructibleStage base a)
  have defined : ℒₛₑₜ-predicate[V] P := by
    have stages := (relativeConstructibleStage_defines (V := V)).to_definable
    unfold P
    definability
  refine transfinite_induction P defined ?_ α
  intro a previous
  change IsTransitive (relativeConstructibleStage base (a : V))
  obtain ⟨f, seq, length, records, stage⟩ := stage_history base a
  rw [stage]
  unfold UnionHierarchy.step
  rw [length]
  by_cases zero : (a : V) = ∅
  · rw [ite_eq_left zero]
    infer_instance
  rw [ite_eq_right zero]
  by_cases next : (a : V) = SetTheory.succ (⋃ˢ (a : V))
  · rw [ite_eq_left next]
    have inside : ⋃ˢ (a : V) ∈ (a : V) := (congrArg (fun t : V => ⋃ˢ (a : V) ∈ t) next).mpr (mem_succ_self _)
    rw [records _ inside]
    exact definableSubsets_transitive (previous (IsOrdinal.of_mem inside).toOrdinal inside)
  rw [ite_eq_right next]
  apply IsTransitive.sUnion
  intro z h
  obtain ⟨i, entry⟩ := mem_range_iff.mp h
  have inside : i ∈ (a : V) := length ▸ seq.lt_lh_of_mem entry
  rw [← seq.znth_eq_of_mem entry, records _ inside]
  exact previous (IsOrdinal.of_mem inside).toOrdinal inside

theorem stage_successor (base : V) (α : Ordinal V) :
    relativeConstructibleStage base (α.succ : V) = definableSubsets (relativeConstructibleStage base (α : V)) := by
  obtain ⟨f, _, length, records, stage⟩ := stage_history base α.succ
  rw [stage]
  unfold UnionHierarchy.step
  have populated : SetTheory.succ (α : V) ≠ ∅ := fun eq => not_mem_empty (eq ▸ mem_succ_self (α : V))
  rw [length, Ordinal.succ_val, ite_eq_right populated, union_successor α.ordinal, ite_eq_left rfl]
  exact congrArg definableSubsets (records (α : V) (mem_succ_self (α : V)))

theorem mem_stage_limit (base : V) (α : Ordinal V) (nonzero : (α : V) ≠ ∅)
    (limit : (α : V) ≠ SetTheory.succ (⋃ˢ (α : V))) (z : V) :
    z ∈ relativeConstructibleStage base (α : V) ↔
      ∃ β ∈ (α : V), z ∈ relativeConstructibleStage base β := by
  obtain ⟨f, seq, length, records, stage⟩ := stage_history base α
  rw [stage, UnionHierarchy.step, length, ite_eq_right nonzero, ite_eq_right limit]
  constructor
  · rintro member
    obtain ⟨value, atF, inside⟩ := mem_sUnion_iff.mp member
    obtain ⟨β, pair⟩ := mem_range_iff.mp atF
    have below : β ∈ (α : V) := length ▸ seq.lt_lh_of_mem pair
    exact ⟨β, below, (records β below) ▸ (seq.znth_eq_of_mem pair).symm ▸ inside⟩
  · rintro ⟨β, below, inside⟩
    have entry := seq.znth (length.symm ▸ below)
    exact mem_sUnion_iff.mpr ⟨_, mem_range_iff.mpr ⟨β, entry⟩, (records β below).symm ▸ inside⟩

theorem stages_monotone (base : V) (α : Ordinal V) :
    ∀ β ∈ (α : V), relativeConstructibleStage base β ⊆ relativeConstructibleStage base (α : V) := by
  let P (a : V) := ∀ b ∈ a, relativeConstructibleStage base b ⊆ relativeConstructibleStage base a
  have defined : ℒₛₑₜ-predicate[V] P := by
    have stages := (relativeConstructibleStage_defines (V := V)).to_definable
    unfold P
    definability
  refine transfinite_induction P defined ?_ α
  intro a previous β before z atZ
  obtain ⟨f, seq, length, records, stage⟩ := stage_history base a
  rw [stage]
  unfold UnionHierarchy.step
  rw [length, ite_eq_right (fun eq => not_mem_empty (eq ▸ before))]
  by_cases next : (a : V) = SetTheory.succ (⋃ˢ (a : V))
  · rw [ite_eq_left next]
    have prior : ⋃ˢ (a : V) ∈ (a : V) := (congrArg (fun t : V => ⋃ˢ (a : V) ∈ t) next).mpr (mem_succ_self _)
    rw [records _ prior]
    apply stage_subset_definable (stages_transitive base (IsOrdinal.of_mem prior).toOrdinal)
    rcases mem_succ_iff.mp (next ▸ before) with same | earlier
    · exact same ▸ atZ
    · exact previous (IsOrdinal.of_mem prior).toOrdinal prior β earlier z atZ
  rw [ite_eq_right next]
  have index : β ∈ lh f := length.symm ▸ before
  have value : relativeConstructibleStage base β ∈ range f :=
    mem_range_iff.mpr ⟨β, records β before ▸ seq.znth index⟩
  exact mem_sUnion_iff.mpr ⟨_, value, atZ⟩

theorem stages_subset (X : V) {α β : Ordinal V} (h : α ≤ β) :
    relativeConstructibleStage X (α : V) ⊆ relativeConstructibleStage X (β : V) := by
  rcases lt_or_eq_of_le h with before | rfl
  · exact stages_monotone X β α before
  · exact subset_refl _

theorem stage_in_class (X : V) (α : Ordinal V) : RelativeConstructible X (relativeConstructibleStage X (α : V)) :=
  ⟨α.succ, α.succ.ordinal, (stage_successor X α).symm ▸ stage_mem_definable (relativeConstructibleStage X (α : V))⟩

theorem stage_zero (X : V) : relativeConstructibleStage X (∅ : V) = TransitiveClosure.transClosure ({X} : V) := by
  let zero : Ordinal V := ⟨∅, inferInstance⟩
  obtain ⟨f, _, length, _, stage⟩ := stage_history X zero
  change lh f = ∅ at length
  change relativeConstructibleStage X ∅ = _ at stage
  rw [stage, UnionHierarchy.step, ite_eq_left length]

theorem base_in_class (X : V) : RelativeConstructible X X := by
  exact ⟨∅, inferInstance, (stage_zero X).symm ▸
    TransitiveClosure.self_subset_transClosure (x := ({X} : V)) X (mem_singleton_iff.mpr rfl)⟩

theorem stage_zero_of_transitive {X : V} (transitive : IsTransitive X) :
    relativeConstructibleStage X (∅ : V) = insert X X := by
  rw [stage_zero]
  symm
  apply TransitiveClosure.eq_transClosure_of_subset_subset
  · intro y hy
    exact mem_insert.mpr (.inl (mem_singleton_iff.mp hy))
  · intro y hy
    have root : X ∈ TransitiveClosure.transClosure ({X} : V) :=
      TransitiveClosure.self_subset_transClosure X (mem_singleton_iff.mpr rfl)
    exact (mem_insert.mp hy).elim (fun eq => eq.symm ▸ root)
      (fun member => TransitiveClosure.isTransitive_transClosure.transitive X root y member)
  · constructor
    intro a ha x hx
    rcases mem_insert.mp ha with rfl | inside
    · exact mem_insert.mpr (.inr hx)
    · exact mem_insert.mpr (.inr (transitive.transitive a inside x hx))

theorem class_mem {X a b : V} (present : RelativeConstructible X a) (inside : b ∈ a) : RelativeConstructible X b := by
  obtain ⟨α, ordinal, present⟩ := present
  exact ⟨α, ordinal, (stages_transitive X ordinal.toOrdinal).transitive a present b inside⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Ordinality is absolute between an ambient model and a transitive set. -/
theorem ordinal_in_transitive_iff {S : V} (transitive : IsTransitive S) (a : StagePoint S) :
    IsOrdinal.dfn.Evalb ![a] ↔ IsOrdinal a.val := by
  simp [IsOrdinal.dfn, IsTransitive.dfn, isOrdinal_iff, subset_def]
  constructor
  · rintro ⟨trans, tri⟩
    exact ⟨⟨fun x hx y hy =>
      trans x (transitive.transitive _ a.property _ hx) hx y
        (transitive.transitive x (transitive.transitive _ a.property _ hx) y hy) hy⟩,
      fun x hx y hy => tri x (transitive.transitive _ a.property _ hx) hx
        y (transitive.transitive _ a.property _ hy) hy⟩
  · rintro ⟨trans, tri⟩
    exact ⟨fun _ _ hx _ _ hy => trans.transitive _ hx _ hy,
      fun _ _ hx _ _ hy => tri _ hx _ hy⟩

/-- Each relative constructible stage contains every smaller ordinal. -/
theorem ordinals_in_stage (X : V) (α : Ordinal V) :
    (α : V) ⊆ relativeConstructibleStage X (α : V) := by
  let P (a : V) := a ⊆ relativeConstructibleStage X a
  have hp : ℒₛₑₜ-predicate[V] P := by
    have := (relativeConstructibleStage_defines (V := V)).to_definable
    unfold P
    definability
  apply transfinite_induction P hp ?_ α
  intro a ih b hb
  let hβ : IsOrdinal b := IsOrdinal.of_mem hb
  let β : Ordinal V := hβ.toOrdinal
  let S := relativeConstructibleStage X b
  have le : β.succ ≤ a := Ordinal.subset_succ_iff.mpr (show β < a from hb)
  have sub : b ⊆ S := ih β hb
  apply stages_subset X le b
  rw [stage_successor]
  by_cases present : b ∈ S
  · exact stage_subset_definable (stages_transitive X β) b present
  · apply subset_defined_in_stage (n := 0) IsOrdinal.dfn ![] sub
    intro x
    have tuple : Fin.cases x (![] : Fin 0 → StagePoint S) = ![x] :=
      funext fun i => Fin.cases rfl (fun j => j.elim0) i
    rw [tuple]
    refine Iff.trans ?_ (ordinal_in_transitive_iff (S := S) (stages_transitive X β) x).symm
    refine ⟨IsOrdinal.of_mem, fun ord => ?_⟩
    let : IsOrdinal x.val := ord
    rcases IsOrdinal.mem_trichotomy (α := x.val) (β := b) with below | same | above
    · exact below
    · exact (present (same ▸ x.property)).elim
    · exact (present ((stages_transitive X β).transitive _ x.property _ above)).elim

/-- The constructible class contains all the ambient ordinals. -/
theorem ordinal_in_class (X : V) (α : Ordinal V) : RelativeConstructible X (α : V) :=
  ⟨α.succ, α.succ.ordinal, ordinals_in_stage X α.succ α (mem_succ_self _)⟩

theorem same_stage {X a b : V} (hasA : RelativeConstructible X a) (hasB : RelativeConstructible X b) :
    ∃ α : Ordinal V, a ∈ relativeConstructibleStage X (α : V) ∧ b ∈ relativeConstructibleStage X (α : V) := by
  obtain ⟨i, iOrd, inI⟩ := hasA
  obtain ⟨j, jOrd, inJ⟩ := hasB
  exact ⟨max iOrd.toOrdinal jOrd.toOrdinal, stages_subset X (le_max_left _ _) _ inI,
    stages_subset X (le_max_right _ _) _ inJ⟩

end OpenTuring.SetTheory.Classes
