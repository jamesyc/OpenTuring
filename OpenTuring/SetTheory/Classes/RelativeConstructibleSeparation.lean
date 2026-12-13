module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleReflection

/-! Separation in a relative constructible class. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem containing_parameters {X : V} {n : Nat} (v : Fin n → ConstructiblePoint X) :
    ∃ a : Ordinal V, ∀ i, (v i).val ∈ relativeConstructibleStage X a.val := by
  induction n with
  | zero => exact ⟨⊥, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a, tail⟩ := ih fun i => v i.succ
    obtain ⟨b, ord, head⟩ := (v 0).property
    let β := ord.toOrdinal
    refine ⟨max a β, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact stages_subset X (le_max_right a β) _ head
    | succ i => exact stages_subset X (le_max_left a β) _ (tail i)

/-- The separation schema with finitely many specified class parameters. -/
theorem class_separation {X : V} (A : ConstructiblePoint X) {n : Nat} (φ : SetTheorySemisentence (n + 1))
    (v : Fin n → ConstructiblePoint X) :
    ∃ B : ConstructiblePoint X, ∀ x : ConstructiblePoint X,
      x.val ∈ B.val ↔ x.val ∈ A.val ∧ φ.Evalb (x :> v) := by
  obtain ⟨a, ordinal, inA⟩ := A.property
  obtain ⟨b, params⟩ := containing_parameters v
  let α := max ordinal.toOrdinal b
  obtain ⟨δ, beyond, reflects⟩ := reflecting_stage X α φ
  let S := relativeConstructibleStage X δ.val
  let vals (i : Fin n) : StagePoint S := ⟨(v i).val,
    stages_subset X ((le_max_right _ _).trans (le_of_lt beyond)) _ (params i)⟩
  have agrees : includeStage X δ ∘ vals = v := funext fun _ => Subtype.ext rfl
  have aIn : A.val ∈ S := stages_subset X ((le_max_left _ _).trans (le_of_lt beyond)) _ inA
  let read (x : V) := (relativize X φ).Eval (x :> fun i => (v i).val) id
  have readDef : ℒₛₑₜ-predicate[V] read := by
    let args : Fin (n + 1) → SetTheorySemiterm V 1 := #0 :> fun i => &((v i).val)
    refine ⟨(Rew.subst args) ▹ relativize X φ, fun e => ?_⟩
    have values : Semiterm.val e id ∘ args = e 0 :> fun i : Fin n => (v i).val := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [Semiformula.eval_substs, values]
  let found := sep S read readDef
  have spec (x : V) : x ∈ found ↔ x ∈ S ∧ read x := by simp only [found, mem_sep_iff]
  have guard (x : ConstructiblePoint X) : read x.val ↔ φ.Evalb (x :> v) := by
    have law := relativize_eval X φ (x :> v)
    have input : Subtype.val ∘ (x :> v) = x.val :> (Subtype.val ∘ v) := by
      simp only [Matrix.comp_vecCons'']
    rw [input] at law
    exact law
  have defined := subset_defined_in_stage φ vals (fun x hx => ((spec x).mp hx).1) fun x => by
    have readStage := reflects (Fin.cases x vals)
    have values : includeStage X δ ∘ Fin.cases x vals = includeStage X δ x :> v := by
      rw [show Fin.cases x vals = x :> vals from rfl, Matrix.comp_vecCons'', agrees]
    rw [values] at readStage
    exact ((spec x.val).trans (and_iff_right x.property)).trans ((guard _).trans readStage.symm)
  have belongs : RelativeConstructible X found :=
    ⟨δ.succ, δ.succ.ordinal, (stage_successor X δ).symm ▸ defined⟩
  refine ⟨⟨A.val ∩ found, class_inter A.property belongs⟩, fun x => ?_⟩
  rw [mem_inter_iff, spec, guard]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (stages_transitive X δ).transitive A.val aIn x.val h.1, h.2⟩⟩

/-- Move the finitely many used free variables into the parameter suffix. -/
theorem bind_free_parameters {M : Type} [SetStructure M] {k : Nat}
    (φ : SetTheorySemiproposition k) (params : Nat → M) :
    ∃ (n : Nat) (ψ : SetTheorySemisentence (n + k)) (values : Fin n → M),
      ∀ v : Fin k → M, ψ.Evalb (Fin.append v values ∘ Fin.cast (Nat.add_comm n k)) ↔ φ.Eval v params := by
  let n := φ.fvSup + 1
  let place (m : Nat) : Fin n :=
    if h : m < φ.fvSup then ⟨m, h.trans (Nat.lt_succ_self _)⟩ else ⟨φ.fvSup, Nat.lt_succ_self _⟩
  let rewrite : Rew ℒₛₑₜ Nat k Empty (n + k) :=
    Rew.bind (fun i => #((i.castAdd n).cast (Nat.add_comm k n)))
      (fun m => #(((place m).natAdd k).cast (Nat.add_comm k n)))
  let values (i : Fin n) := params i.val
  refine ⟨n, rewrite ▹ φ, values, fun v => ?_⟩
  rw [Semiformula.Evalb.eq_1, Semiformula.eval_rew]
  have inputs : Semiterm.val (Fin.append v values ∘ Fin.cast (Nat.add_comm n k)) Empty.elim ∘
      rewrite ∘ Semiterm.bvar = v := by
    funext i
    change (Fin.append v values ∘ Fin.cast (Nat.add_comm n k)) ((i.castAdd n).cast (Nat.add_comm k n)) = v i
    simp
  rw [inputs]
  apply Semiformula.eval_iff_of_funEqOn
  intro m used
  have hm := Semiformula.lt_fvSup_of_fvar? used
  change (Fin.append v values ∘ Fin.cast (Nat.add_comm n k)) (((place m).natAdd k).cast (Nat.add_comm k n)) = params m
  simp only [Function.comp_def, Fin.cast_cast, Fin.cast_eq_self]
  rw [Fin.append_right]
  simp [values, place, hm]

end OpenTuring.SetTheory.Classes
