module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleFormulas
public import OpenTuring.SetTheory.Recursion.FoundationIteration

/-! Bounds for witnesses to ordinary first-order formulas in the relative
constructible class. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (boundedCollection_of_zf)

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

abbrev RelativeStage (X : V) (a : Ordinal V) := StagePoint (relativeConstructibleStage X (a : V))

def readAt (X : V) {n : Nat} (φ : SetTheorySemisentence (n + 1)) (args y : V) : Prop :=
  (relativize X φ).Eval (y :> fun i => znth args (i.rev.val : V)) id

private theorem readAt_definable (X : V) {n : Nat} (φ : SetTheorySemisentence (n + 1)) :
    ℒₛₑₜ-relation[V] (readAt X φ) := by
  have eval : (ℒₛₑₜ).Definable (fun v : Fin (n + 1) → V => (relativize X φ).Eval v id) :=
    ⟨relativize X φ, fun _ => Iff.rfl⟩
  let args (i : Fin (n + 1)) (v : Fin 2 → V) := (v 1 :> fun j : Fin n => znth (v 0) (j.rev.val : V)) i
  have parts (i : Fin (n + 1)) : (ℒₛₑₜ).DefinableFunction (args i) := by
    cases i using Fin.cases with
    | zero => exact DefinableFunction.projection 1
    | succ j =>
      change (ℒₛₑₜ).DefinableFunction (fun v : Fin 2 → V => znth (v 0) (j.rev.val : V))
      definability
  exact Definable.substitution (f := args) eval parts

def WitnessBound (X : V) {n : Nat} (φ : SetTheorySemisentence (n + 1)) (a b : V) : Prop :=
  ∀ args ∈ tupleUniverse (relativeConstructibleStage X a),
    (∃ y, RelativeConstructible X y ∧ readAt X φ args y) →
    ∃ y ∈ relativeConstructibleStage X b, readAt X φ args y

private theorem class_read_definable (X : V) {n : Nat} (φ : SetTheorySemisentence (n + 1)) :
    ℒₛₑₜ-relation[V] (fun args y => RelativeConstructible X y ∧ readAt X φ args y) := by
  let : ℒₛₑₜ-relation[V] RelativeConstructible := (relativeConstructible_defines (V := V)).to_definable
  exact (DefinableRel.comp (P := RelativeConstructible) (DefinableFunction.const X)
    (DefinableFunction.projection 1)).and (readAt_definable X φ)

private theorem stage_definable (X : V) : ℒₛₑₜ-function₁[V] (relativeConstructibleStage X) := by
  let : ℒₛₑₜ-function₂[V] relativeConstructibleStage := (relativeConstructibleStage_defines (V := V)).to_definable
  exact DefinableFunction₂.comp (F := relativeConstructibleStage)
    (DefinableFunction.const X) (DefinableFunction.projection 0)

theorem witnessBound_definable (X : V) {n : Nat} (φ : SetTheorySemisentence (n + 1)) :
    ℒₛₑₜ-relation[V] (WitnessBound X φ) := by
  let := stage_definable X
  let : ℒₛₑₜ-relation[V] (fun a t => t ∈ tupleUniverse a) := (tupleUniverse_defines (V := V)).to_definable
  have tuples : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => v 0 ∈ tupleUniverse (relativeConstructibleStage X (v 1))) :=
    DefinableRel.comp (P := fun a t => t ∈ tupleUniverse a)
      (DefinableFunction₁.comp (F := relativeConstructibleStage X) (DefinableFunction.projection 1))
      (DefinableFunction.projection 0)
  have eligible : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => ∃ y, RelativeConstructible X y ∧ readAt X φ (v 0) y) :=
    Definable.exs ((class_read_definable X φ).retraction ![1, 0])
  have reads : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => readAt X φ (v 1) (v 0)) :=
    (readAt_definable X φ).retraction ![1, 0]
  have inside : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => v 0 ∈ relativeConstructibleStage X (v 3)) :=
    DefinableRel.comp (P := Membership.mem)
      (DefinableFunction₁.comp (F := relativeConstructibleStage X) (DefinableFunction.projection 3))
      (DefinableFunction.projection 0)
  exact Definable.all (tuples.imp (eligible.imp (Definable.exs (inside.and reads))))

theorem witnessBound_exists (X a : V) {n : Nat} (φ : SetTheorySemisentence (n + 1)) :
    ∃ b : Ordinal V, WitnessBound X φ a (b : V) := by
  let eligible (args y : V) := RelativeConstructible X y ∧ readAt X φ args y
  obtain ⟨C, witnesses⟩ := boundedCollection_of_zf eligible (class_read_definable X φ)
    (tupleUniverse (relativeConstructibleStage X a))
  let : ℒₛₑₜ-relation[V] RelativeConstructible := (relativeConstructible_defines (V := V)).to_definable
  let keep := sep C (RelativeConstructible X)
    (DefinableRel.comp (P := RelativeConstructible) (DefinableFunction.const X) (DefinableFunction.projection 0))
  obtain ⟨b, cover⟩ := class_set_stage (A := keep) (fun y hy => (mem_sep_iff.mp hy).2)
  refine ⟨b, fun args tuple available => ?_⟩
  obtain ⟨y, hy, relative, reads⟩ := witnesses args tuple available
  exact ⟨y, cover y (mem_sep_iff.mpr ⟨hy, relative⟩), reads⟩

theorem witnesses_of_bound (X : V) (a b : Ordinal V) {n : Nat} (φ : SetTheorySemisentence (n + 1))
    (bound : WitnessBound X φ (a : V) (b : V)) (params : Fin n → RelativeStage X a)
    (existsY : ∃ y : ConstructiblePoint X, φ.Evalb (Fin.cases y (includeStage X a ∘ params))) :
    ∃ z : RelativeStage X b, φ.Evalb (Fin.cases (includeStage X b z) (includeStage X a ∘ params)) := by
  obtain ⟨args, matched⟩ := matching_arguments_exist params
  have read (y : ConstructiblePoint X) : readAt X φ args y.val ↔
      φ.Evalb (Fin.cases y (includeStage X a ∘ params)) := by
    have operands : Subtype.val ∘ Fin.cases y (includeStage X a ∘ params) =
        (y.val :> fun i : Fin n => znth args (i.rev.val : V)) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact (matched.reads i).symm
    have eval := relativize_eval X φ (Fin.cases y (includeStage X a ∘ params))
    rw [operands] at eval
    exact eval
  obtain ⟨y, witness⟩ := existsY
  have tuple : args ∈ tupleUniverse (relativeConstructibleStage X (a : V)) :=
    (mem_tupleUniverse _ _).mpr ⟨matched.tuple.1, matched.tuple.2.1.symm ▸ ofNat_mem_ω n, matched.tuple.2.2⟩
  obtain ⟨z, inside, found⟩ := bound args tuple ⟨y.val, y.property, (read y).mpr witness⟩
  exact ⟨⟨z, inside⟩, (read (includeStage X b ⟨z, inside⟩)).mp found⟩

/-- For a fixed formula and one stage of parameters, collect witnesses to
its existential assertion in one later stage. -/
theorem exists_witness_stage (X : V) (a : Ordinal V) {n : Nat}
    (φ : SetTheorySemisentence (n + 1)) :
    ∃ b : Ordinal V, a ≤ b ∧ ∀ v : Fin n → RelativeStage X a,
      (∃ y : ConstructiblePoint X, φ.Evalb (Fin.cases y (includeStage X a ∘ v))) →
      ∃ y : RelativeStage X b,
        φ.Evalb (Fin.cases (includeStage X b y) (includeStage X a ∘ v)) := by
  obtain ⟨c, bound⟩ := witnessBound_exists X a.val φ
  refine ⟨max a c, le_max_left _ _, fun v found => ?_⟩
  obtain ⟨z, reads⟩ := witnesses_of_bound X a c φ bound v found
  let y : RelativeStage X (max a c) := ⟨z.val, stages_subset X (le_max_right a c) _ z.property⟩
  have same : includeStage X (max a c) y = includeStage X c z := Subtype.ext rfl
  exact ⟨y, same.symm ▸ reads⟩

end OpenTuring.SetTheory.Classes
