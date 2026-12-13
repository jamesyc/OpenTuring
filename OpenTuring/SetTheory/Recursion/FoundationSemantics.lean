module
public import OpenTuring.SetTheory.Recursion.FoundationSyntax
public import Foundation.FirstOrder.SetTheory.Recursion

/- The graph interpretation is adapted from Foundation's
   FirstOrder/SetTheory/Recursion/Blueprint.lean, under the Apache License,
   Version 2.0. See Vendor/FOUNDATION_LICENSE. -/

/-! Semantics of the ordinal recursion formulas, using Foundation's transfinite recursion. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem union_successor {α : V} (ordinal : IsOrdinal α) : ⋃ˢ (SetTheory.succ α) = α := by
  apply mem_ext_iff.mpr
  intro z
  rw [mem_sUnion_iff]
  constructor
  · rintro ⟨a, earlier, hit⟩
    rcases mem_succ_iff.mp earlier with rfl | before
    · exact hit
    · exact ordinal.toIsTransitive.transitive a before z hit
  · exact fun hit => ⟨α, mem_succ_self α, hit⟩

variable (V)

structure Construction {k : ℕ} (p : RecursionBlueprint k) where
  /-- The update function with the parameters held fixed. -/
  map : (Fin k → V) → V → V
  map_defined : DefinedFunction (fun v ↦ map (v ·.succ) (v 0)) p.graph

variable {V}

namespace Construction

variable {k : ℕ} {p : RecursionBlueprint k} (c : Construction V p) (v : Fin k → V)

instance map_definable : ℒₛₑₜ-function₁ c.map v := by
  refine ⟨(Rew.embSubsts (#0 :> #1 :> fun i : Fin k ↦ &(v i))) ▹ p.graph, ?_⟩
  intro x
  simpa [Semiformula.eval_embSubsts, Matrix.comp_vecCons', Function.comp_def]
    using c.map_defined.iff (x 0 :> x 1 :> v)

set_option linter.flexible false in
lemma isAttempt_defined : Defined (fun v ↦ SetTheory.IsAttempt (c.map (v ·.succ)) (v 0) :
    (Fin (k + 1) → V) → Prop) p.isAttempt_dfn := .mk fun v ↦ by
  have hsplit {p : Fin (k + 1) → Prop} :
      (∀ i : Fin (k + 1), p i) ↔ (p 0 ∧ ∀ i : Fin k, p i.succ) := by
    refine Iff.intro (fun h ↦ ⟨h 0, fun i ↦ h (i.succ)⟩) fun h i ↦ ?_
    apply by_cases (p := i = 0) (q := p i) (by aesop)
    intro hi
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hi
    exact hj ▸ h.2 j
  simp [IsAttempt, RecursionBlueprint.isAttempt_dfn]
  simp [Semiformula.eval_nestFormulaeFunc, ← Semiformula.Evalb.eq_1]
  intro hseq
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  apply forall_congr'
  intro y
  simp [hsplit, c.map_defined.iff]
  simp only [← eq_iff_iff (a := ⟨x, y⟩ₖ ∈ v 0)]
  apply eq_iff_eq_cancel_left.mpr
  simp only [eq_iff_iff]
  constructor <;> intro h
  · specialize h (c.map (fun x ↦ v x.succ) ((v 0) ↾ x))
    refine h ?_
    intro v_1 h₂
    aesop
  · intro x_1 h₂
    specialize h₂ (((v 0) ↾ x) :> (Matrix.vecTail v))
    subst h
    simp_all only [Matrix.cons_val_zero, Matrix.cons_val_succ, forall_const]
    refine (h₂ ?_).symm
    aesop

@[simp] lemma eval_isAttempt_dfn {v} : p.isAttempt_dfn.Evalb v ↔
  SetTheory.IsAttempt (c.map (v ·.succ)) (v 0) := c.isAttempt_defined.iff v

/-- Transfinite recursion with the parameters held fixed. -/
noncomputable def result (α : V) : V :=
  transfiniteRec (c.map v) (c.map_definable v) α

lemma result_graph (y α : V) : y = c.result v α ↔
    (IsOrdinal α → ∃ f, SetTheory.IsAttempt (c.map v) f ∧ lh f = SetTheory.succ α ∧ ⟨α, y⟩ₖ ∈ f) ∧
    (¬IsOrdinal α → y = ∅) := by
  classical
  let F := c.map v
  let hF := c.map_definable v
  by_cases ord : IsOrdinal α
  · let a : Ordinal V := ord.toOrdinal
    obtain ⟨f, attempt, length⟩ := attempt_function_exists F hF a.succ
    have inside : α ∈ lh f := length.symm ▸ mem_succ_self α
    have entry : ⟨α, c.result v α⟩ₖ ∈ f := by
      apply (attempt.2 α inside _).mpr
      have cut : f ↾ α = replAttemptOrEmpty F hF a :=
        IsAttempt.isAttempt_restrict_eq_of_le
          (α := a.succ) (β := a) (fun x hx => mem_succ_iff.mpr (.inr hx))
          attempt (replAttemptOrEmpty_aux F hF a) length (lh_replAttemptOrEmpty_eq F hF a)
      unfold result transfiniteRec
      rw [ite_eq_left ord]
      exact congrArg F cut.symm
    simp only [ord, not_true, true_implies, false_implies, and_true]
    refine ⟨fun eq => ⟨f, attempt, length, eq.symm ▸ entry⟩, ?_⟩
    rintro ⟨g, attemptG, _, entryG⟩
    exact SetTheory.IsAttempt.eq_of_isAttempt attemptG attempt (γ := a) entryG entry
  · simp [result, transfiniteRec, ord]

lemma result_spec_of_isOrdinal (α : V) [ord : IsOrdinal α] :
    ∃ f, SetTheory.IsAttempt (c.map v) f ∧ lh f = SetTheory.succ α ∧ ⟨α, c.result v α⟩ₖ ∈ f :=
  ((c.result_graph v _ α).mp rfl).1 ord

lemma result_eq_of_mem {f y : V} (α : V) (attempt : SetTheory.IsAttempt (c.map v) f)
    (entry : ⟨α, y⟩ₖ ∈ f) : y = c.result v α := by
  let : IsOrdinal α := attempt.1.isOrdinal_of_mem_domain (mem_domain_of_kpair_mem entry)
  obtain ⟨g, other, _, value⟩ := c.result_spec_of_isOrdinal v α
  exact SetTheory.IsAttempt.eq_of_isAttempt attempt other (γ := IsOrdinal.toOrdinal α) entry value

/-- The history strictly before an ordinal computes its value by the update map. -/
lemma result_history (α : Ordinal V) :
    ∃ f : V, Seq f ∧ lh f = (α : V) ∧
      (∀ β ∈ (α : V), znth f β = c.result v β) ∧
      c.result v (α : V) = c.map v f := by
  obtain ⟨g, attempt, length, here⟩ := c.result_spec_of_isOrdinal v (α : V)
  have bound : (α : V) ⊆ lh g := by
    rw [length]
    exact fun x hx => mem_succ_iff.mpr (.inr hx)
  let f := g ↾ (α : V)
  have seq : Seq f := attempt.1.restrict bound
  have size : lh f = (α : V) := attempt.1.lh_restrict bound
  refine ⟨f, seq, size, ?_, ?_⟩
  · intro β earlier
    have entry := seq.znth (size.symm ▸ earlier)
    have onG := SetTheory.restrict_subset g (α : V) _ entry
    exact c.result_eq_of_mem v β attempt onG
  · exact (attempt.2 (α : V) (length.symm ▸ mem_succ_self _) _).mp here

set_option linter.flexible false in
lemma result_defined : DefinedFunction (fun v ↦ c.result (v ·.succ) (v 0) : (Fin (k + 1) → V) → V)
    p.result_dfn := .mk fun v ↦ by
  simp [RecursionBlueprint.result_dfn, result_graph, c.eval_isAttempt_dfn, -and_congr_left_iff]
  refine and_congr ?_ ?_
  · refine eq_iff_iff.mp ?_
    refine implies_congr rfl ?_
    refine eq_iff_iff.mpr ?_
    refine Iff.intro (fun h ↦ ?_) (by aesop)
    · rcases h with ⟨f, hf, hmemf⟩
      exact ⟨f, hf, hmemf.1.symm, hmemf.2⟩
  · rfl

/- TODO: Once the Lévy hierarchy has been added, add a `Δ` version. -/
-- lemma result_defined_delta : DefinedFunction
--     (fun v ↦ c.result (v ·.succ) (v 0) : (Fin (k + 1) → V) → V) p.resultDeltaDef :=
--   c.result_defined.graph_delta

@[simp] lemma result_defined_iff (v : Fin (k + 2) → V) :
    p.result_dfn.Evalb v ↔ v 0 = c.result (v ·.succ.succ) (v 1) := c.result_defined.iff v

instance result_definable : (ℒₛₑₜ).DefinableFunction
    (fun v ↦ c.result (v ·.succ) (v 0) : (Fin (k + 1) → V) → V) :=
  c.result_defined.to_definable

instance result_definable' : ℒₛₑₜ-function₁ (c.result v) := by
  unfold Language.DefinableFunction₁
  unfold Language.DefinableFunction
  refine ⟨(Rew.embSubsts (#0 :> #1 :> fun i : Fin k ↦ &(v i))) ▹ p.result_dfn, fun v_1 ↦ ?_⟩
  simp [c.result_defined_iff]

end Construction

end OpenTuring.SetTheory.Recursion
