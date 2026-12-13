module
public import OpenTuring.Theory.I0.UltrapowerSemantics
public import OpenTuring.Theory.I0.ClassMap
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.SetTheory.Recursion.FoundationGraphIteration

/-! Constructible representatives and their evaluation under the witness. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Recursion (functionFromRelation)

open OpenTuring.SetTheory.Graphs (atDef)

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : V}

local notation "W" => ConstructiblePoint X

variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Representative.class_function (f : Representative X) : f.graph ∈ ((range f.graph : W) ^ basePoint X : W) := by
  rw [class_function_iff, class_range_val]
  exact f.total

theorem Representative.value_of_entry (f : Representative X) (x y : W)
    (hx : x ∈ basePoint X) (edge : (⟨x,y⟩ₖ : W) ∈ f.graph) :
    value f.graph x = y :=
  value_eq_of_unique edge
    (fun _ other => (exists_unique_of_mem_function f.class_function x hx).unique other edge)

theorem Representative.value_entry (f : Representative X) (x : W) (hx : x ∈ basePoint X) :
    (⟨x, value f.graph x⟩ₖ : W) ∈ f.graph := by
  obtain ⟨y, hy⟩ := exists_unique_of_mem_function f.class_function x hx
  rw [f.value_of_entry x y hx hy.1]
  exact hy.1

theorem Representative.function_exists (F : W → W) (defined : ℒₛₑₜ-function₁[W] F) :
    ∃ f : Representative X, ∀ x ∈ (basePoint X), (⟨x, F x⟩ₖ : W) ∈ f.graph := by
  let B := repl F defined (basePoint X)
  have reads : ℒₛₑₜ-relation (fun x y => y = F x) := defined.retraction ![1,0]
  have each (i : W) (hi : i ∈ (basePoint X)) : ∃! y, y ∈ B ∧ y = F i :=
    ⟨F i, ⟨(repl_spec defined).mpr ⟨i, hi, rfl⟩, rfl⟩, fun _ h => h.2⟩
  obtain ⟨g, fn, graph⟩ := functionFromRelation reads each
  have total := (class_function_iff g (basePoint X) B).mp fn
  exact ⟨⟨g, mem_function_range_of_mem_function total⟩, fun i hi =>
    (graph i (F i)).mpr ⟨hi, (repl_spec defined).mpr ⟨i, hi, rfl⟩, rfl⟩⟩

noncomputable def Representative.ofDefinable (F : W → W) (defined : ℒₛₑₜ-function₁[W] F) : Representative X :=
  (Representative.function_exists F defined).choose

theorem Representative.ofDefinable_entry (F : W → W) (defined : ℒₛₑₜ-function₁[W] F) (x : W) (hi : x ∈ (basePoint X)) :
    (⟨x, F x⟩ₖ : W) ∈ (Representative.ofDefinable F defined).graph :=
  (Representative.function_exists F defined).choose_spec x hi

theorem Representative.ofDefinable_value (F : W → W) (defined : ℒₛₑₜ-function₁[W] F) (x : W) (hi : x ∈ (basePoint X)) :
    (value (Representative.ofDefinable F defined).graph x : W) = F x := by
  let g := (Representative.ofDefinable F defined).class_function
  exact value_eq_of_unique (Representative.ofDefinable_entry F defined x hi)
    (fun _ edge => (exists_unique_of_mem_function g x hi).unique edge (Representative.ofDefinable_entry F defined x hi))

noncomputable def Representative.constant (a : W) : Representative X :=
  Representative.ofDefinable (fun _ => a) (DefinableFunction.const a)

theorem Representative.constant_entry (a x : W) (hx : x ∈ (basePoint X)) :
    (⟨x,a⟩ₖ : W) ∈ (Representative.constant a).graph := Representative.ofDefinable_entry _ _ _ hx

theorem Representative.constant_value (a x : W) (hx : x ∈ (basePoint X)) :
    (value (Representative.constant a).graph x : W) = a := Representative.ofDefinable_value _ _ _ hx

theorem embedding_at_eval (U : V) (a : W) (y : V) :
    MapAt X U a.val y ↔ ValueAt X U (Representative.constant a).graph.val y := by
  have reading : MapAt X U a.val y ↔ RelativeConstructible X a.val ∧
      ∃ f : V, Admissible X f ∧ (∀ t ∈ X, ⟨t,a.val⟩ₖ ∈ f) ∧ ValueAt X U f y := by
    have read (g x z : V) : atDef.Eval (g :> x :> fun _ : Fin 1 => z) Empty.elim ↔ ⟨x,z⟩ₖ ∈ g :=
      (eval_three atDef _ _ _).trans (at_defines.iff ![g, x, z])
    have good (base f : V) : constructibleFunctionDef.Eval (base :> fun _ : Fin 1 => f) Empty.elim ↔ Admissible base f := by
      simp only [Admissible, Matrix.vec_single_eq_const]
    have result (base U f z : V) :
        ultrapowerValueDef.Eval (base :> U :> f :> fun _ : Fin 1 => z) Empty.elim ↔ ValueAt base U f z := by
      simp only [ValueAt, Matrix.vec_single_eq_const]
    simp [MapAt, ultrapowerEmbeddingDef, read, good, result, relativeConstructible_defines.iff,
      Matrix.vec_single_eq_const, Matrix.comp_vecCons', Function.comp_def]
  rw [reading]
  have atConst (t : V) (ht : t ∈ X) : ⟨t, a.val⟩ₖ ∈ (Representative.constant a).graph.val := by
    let p : W := ⟨t, class_mem (basePoint X).property ht⟩
    exact (class_entry_iff _ p a).mp (Representative.constant_entry a p ht)
  constructor
  · rintro ⟨_, f, allowed, agrees, v⟩
    obtain ⟨r, rfl⟩ := (representative_eval X f).mp allowed
    have eq : r.graph.val = (Representative.constant a).graph.val := by
      let B : V := range r.graph.val ∪ range (Representative.constant a).graph.val
      have rFn : r.graph.val ∈ B ^ X :=
        mem_function_of_mem_function_of_subset r.total (subset_union_left _ _)
      have cFn : (Representative.constant a).graph.val ∈ B ^ X :=
        mem_function_of_mem_function_of_subset (Representative.constant a).total (subset_union_right _ _)
      apply function_ext rFn cFn
      intro x hx z _ entry
      have coordinate : z = a.val := (exists_unique_of_mem_function r.total x hx).unique entry (agrees x hx)
      exact coordinate.symm ▸ atConst x hx
    exact eq ▸ v
  · intro v
    exact ⟨a.property, _, (Representative.constant a).admissible, atConst, v⟩

end OpenTuring.Theory.I0
