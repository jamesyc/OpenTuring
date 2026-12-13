module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.NormalizedMeasure
public import Mathlib.Tactic.FinCases

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.FirstOrder.MembershipFragment (Elementary Formula)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.FirstOrder.MembershipFragment (toFormula toFormula_eval)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def graphSlots {n : Nat} (i : Fin n) : Fin 3 → SetTheorySemiterm Empty (n + 2) :=
  ![#(i.succ.succ), #1, #0]

private def atGraphsDef {n : Nat} (φ : Formula n) : SetTheorySemisentence (n + 1) :=
  (toFormula φ).nestFormulae fun i => (Rew.embSubsts (graphSlots i)) ▹ atDef

private theorem atGraphs_eval {n : Nat} (φ : Formula n) (t : V) (f x : Fin n → V)
    (reads : ∀ i y, At (· ∈ ·) (f i) t y ↔ y = x i) :
    (atGraphsDef φ).Evalb (t :> f) ↔ φ.eval (· ∈ ·) x := by
  have decode (i : Fin n) (y : V) :
      ((Rew.embSubsts (graphSlots i)) ▹ atDef).Eval (y :> t :> f) Empty.elim ↔ y = x i := by
    have values : Semiterm.val (y :> t :> f) Empty.elim ∘ graphSlots i = ![f i, t, y] := by
      funext j
      fin_cases j <;> rfl
    rw [Semiformula.eval_embSubsts, values]
    have evaluates : atDef.Eval ![f i,t,y] Empty.elim ↔ At (· ∈ ·) (f i) t y := by
      simpa only [Semiformula.Evalb.eq_1] using OpenTuring.SetTheory.Coding.SetAssignments.eval_atDef (f i) t y
    exact evaluates.trans (reads i y)
  rw [Semiformula.Evalb.eq_1, atGraphsDef, Semiformula.eval_nestFormulae]
  constructor
  · intro holds
    exact (toFormula_eval φ x).mp (holds x fun i => (decode i (x i)).mpr rfl)
  · intro holds values decodes
    have eq : values = x := funext fun i => (decode i (values i)).mp (decodes i)
    exact eq.symm ▸ (toFormula_eval φ x).mpr holds

private def seedEventDef {n : Nat} (φ : Formula n) : SetTheorySemisentence (n + 2) :=
  let evaluated := atGraphsDef φ
  “A C. ∀ t, t ∈ A ↔ t ∈ C ∧ !evaluated t ⋯”

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem seedEvent_eval {n : Nat} (φ : Formula n) (A C : V) (f : Fin n → V) :
    (seedEventDef φ).Evalb (A :> C :> f) ↔
    ∀ t, t ∈ A ↔ t ∈ C ∧ (atGraphsDef φ).Evalb (t :> f) := by
  simp [seedEventDef, ← Semiformula.Evalb.eq_1, Matrix.comp_vecCons', Function.comp_def]

section Constructible

variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => ConstructiblePoint X
local notation "E" => (fun (a b : Point) => a ∈ b)

theorem Representative.reads_value (f : Representative X) (t y : Point) (inside : t ∈ basePoint X) :
    At E f.graph t y ↔ y = f.value t :=
  (class_at_iff f.graph t y).trans (f.value_at t y inside).symm

@[expose] noncomputable def Representative.image {j : Point → Point} (elementary : Elementary E j)
    (fixed : j (basePoint X) = basePoint X) (f : Representative X) : Representative X := by
  let g := j f.graph
  let target := j (range f.graph)
  have function : g ∈ target ^ basePoint X := image_graph_function elementary fixed f
  have raw : g.val ∈ target.val ^ X := (class_function_iff g (basePoint X) target).mp function
  exact ⟨g, mem_function_range_of_mem_function raw⟩

theorem Representative.image_value {j : Point → Point} (elementary : Elementary E j)
    (fixed : j (basePoint X) = basePoint X) (f : Representative X) (t : Point) (inside : t ∈ basePoint X) :
    (f.image elementary fixed).value (j t) = j (f.value t) := by
  have atT := (f.reads_value t (f.value t) inside).mpr rfl
  have image := (SetTheoryMap.relation elementary at_defines ![f.graph, t, f.value t]).mp atT
  have mapped : j t ∈ basePoint X := fixed ▸ (elementary.mem_iff t (basePoint X)).mp inside
  exact ((f.image elementary fixed).reads_value (j t) (j (f.value t)) mapped).mp image |>.symm

private theorem at_image_seed {j : Point → Point} (elementary : Elementary E j)
    (fixed : j (basePoint X) = basePoint X) (f : Representative X) (s y : Point) (inside : s ∈ basePoint X)
    (value : At E (j f.graph) s y) : ∀ z, At E (j f.graph) s z ↔ z = y := by
  intro z
  have found := ((f.image elementary fixed).reads_value s y inside).mp value
  change At E (f.image elementary fixed).graph s z ↔ z = y
  simpa only [← found] using (f.image elementary fixed).reads_value s z inside

/-- Reflect a finite formula about seed values by taking its pointwise
truth set and moving that set and the finitely many graphs together. -/
theorem image_seed_event {j : Point → Point} (elementary : Elementary E j)
    (fixed : j (basePoint X) = basePoint X) {n : Nat} (φ : Formula n) (f : Fin n → Representative X)
    (s : Point) (inside : s ∈ basePoint X) (values : Fin n → Point)
    (reads : ∀ i, At E (j (f i).graph) s (values i)) :
    s ∈ j (event (fun t => φ.eval E (fun i => (f i).value t)) (pointwise_definable φ f)) ↔ φ.eval E values := by
  let C := basePoint X
  let A := event (fun t => φ.eval E (fun i => (f i).value t)) (pointwise_definable φ f)
  let args : Fin (n+2) → Point := A :> C :> fun i => (f i).graph
  have formula : (seedEventDef φ).Evalb args := by
    apply (seedEvent_eval φ A C (fun i => (f i).graph)).mpr
    intro t
    exact (mem_event _ _ t).trans (and_congr_right fun ht =>
      (atGraphs_eval φ t (fun i => (f i).graph) (fun i => (f i).value t)
        (fun i y => (f i).reads_value t y ht)).symm)
  have env : j ∘ args = j A :> C :> fun i => j (f i).graph := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => exact fixed
      | succ i => rfl
  have mapped := (SetTheoryMap.preserves elementary (seedEventDef φ) args).mp formula
  rw [env] at mapped
  exact ((seedEvent_eval φ (j A) C (fun i => j (f i).graph)).mp mapped s).trans
    ⟨fun h => (atGraphs_eval φ s _ values (fun i => at_image_seed elementary fixed (f i) s (values i) inside (reads i))).mp h.2,
      fun truth => ⟨inside, (atGraphs_eval φ s _ values
        (fun i => at_image_seed elementary fixed (f i) s (values i) inside (reads i))).mpr truth⟩⟩

noncomputable def Representative.atSeed {j : Point → Point} (elementary : Elementary E j)
    (fixed : j (basePoint X) = basePoint X) (s : Point) (f : Representative X) : Point :=
  (f.image elementary fixed).value s

theorem Representative.atSeed_iff {j : Point → Point} (elementary : Elementary E j)
    (fixed : j (basePoint X) = basePoint X) (s : Point) (inside : s ∈ basePoint X) (f : Representative X) (y : Point) :
    At E (j f.graph) s y ↔ y = f.atSeed elementary fixed s :=
  (f.image elementary fixed).reads_value s y inside

theorem Representative.atSeed_of_constant {j : Point → Point} (elementary : Elementary E j)
    (fixed : j (basePoint X) = basePoint X) (s : Point) (inside : s ∈ basePoint X)
    (f : Representative X) (x : Point) (constant : ∀ t ∈ basePoint X, At E f.graph t x) :
    f.atSeed elementary fixed s = j x := by
  let C := basePoint X
  let schema : SetTheorySemisentence 3 := “g C x. ∀ t ∈ C, !atDef g t x”
  have read (g B a : Point) : schema.Evalb ![g,B,a] ↔ ∀ t ∈ B, At E g t a := by
    simp [schema, at_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  have mapped := (SetTheoryMap.preserves elementary schema ![f.graph,C,x]).mp ((read _ _ _).mpr constant)
  have args : j ∘ (![f.graph,C,x] : Fin 3 → Point) = ![j f.graph,C,j x] := by
    funext k
    fin_cases k
    · rfl
    · exact fixed
    · rfl
  rw [args] at mapped
  exact ((f.atSeed_iff elementary fixed s inside _).mp ((read _ _ _).mp mapped s inside)).symm

/-- Applying an embedding to the representatives induces an elementary
map on the seed values when it fixes every point of the carrier. -/
theorem lift_fixed_carrier_embedding {j e : Point → Point} (jElementary : Elementary E j) (eElementary : Elementary E e)
    (jFixed : j (basePoint X) = basePoint X) (eFixed : e (basePoint X) = basePoint X)
    (each : ∀ t ∈ basePoint X, e t = t) (s : Point) (inside : s ∈ basePoint X)
    (onto : Function.Surjective (Representative.atSeed jElementary jFixed s)) :
    ∃ lift : Point → Point, Elementary E lift ∧ ∀ f : Representative X,
      lift (f.atSeed jElementary jFixed s) = (f.image eElementary eFixed).atSeed jElementary jFixed s := by
  let atS := Representative.atSeed jElementary jFixed s
  let moved (f : Representative X) := (f.image eElementary eFixed).atSeed jElementary jFixed s
  have evaluates {n : Nat} (φ : Formula n) (f : Fin n → Representative X) :
      φ.eval E (atS ∘ f) ↔ φ.eval E (moved ∘ f) := by
    let images := fun i => (f i).image eElementary eFixed
    let before (t : Point) := φ.eval E (fun i => (f i).value t)
    let after (t : Point) := φ.eval E (fun i => (images i).value t)
    have agree (t : Point) (ht : t ∈ basePoint X) : before t ↔ after t := by
      have evals : (fun i => (images i).value t) = e ∘ fun i => (f i).value t := by
        funext i
        exact (congrArg (images i).value (each t ht).symm).trans ((f i).image_value eElementary eFixed t ht)
      simpa only [before, after, evals] using eElementary φ (fun i => (f i).value t)
    let beforeDef := pointwise_definable φ f
    let afterDef := pointwise_definable φ images
    have sameEvent : event before beforeDef = event after afterDef := by
      apply mem_ext_iff.mpr
      intro t
      exact (mem_event before beforeDef t).trans ((and_congr_right (agree t)).trans (mem_event after afterDef t).symm)
    have atBefore := image_seed_event jElementary jFixed φ f s inside (atS ∘ f) fun i =>
      ((f i).atSeed_iff jElementary jFixed s inside _).mpr rfl
    have atAfter := image_seed_event jElementary jFixed φ images s inside (moved ∘ f) fun i =>
      ((images i).atSeed_iff jElementary jFixed s inside _).mpr rfl
    change s ∈ j (event before beforeDef) ↔ _ at atBefore
    change s ∈ j (event after afterDef) ↔ _ at atAfter
    rw [sameEvent] at atBefore
    exact atBefore.symm.trans atAfter
  let rep (p : Point) := Classical.choose (onto p)
  have repSpec (p : Point) : atS (rep p) = p := Classical.choose_spec (onto p)
  let lift (p : Point) := moved (rep p)
  have atRep (f : Representative X) : lift (atS f) = moved f := by
    have eq := evaluates (.eq 0 1 : Formula 2) ![rep (atS f), f]
    exact eq.mp (repSpec (atS f))
  refine ⟨lift, ?_, atRep⟩
  intro n φ params
  have inputs : atS ∘ (rep ∘ params) = params := funext fun i => repSpec (params i)
  have transferred := evaluates φ (rep ∘ params)
  rw [inputs] at transferred
  exact transferred

end Constructible
end OpenTuring.Theory.I0.Iteration
