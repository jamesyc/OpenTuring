module
public import OpenTuring.Theory.I0.CarrierRestriction
public import OpenTuring.SetTheory.Recursion.FoundationSequences

/-! Restrictions to sets enumerated by the fixed carrier. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Recursion (functionFromRelation)

open OpenTuring.SetTheory.Graphs (atDef)

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {height κ lower X U graph : V}
local notation "W" => ConstructiblePoint X
local notation "C" => basePoint X
attribute [local irreducible] MapAt Witness.classMap

theorem Witness.classMap_preserves_defined (w : Witness height κ lower X U graph)
    {n : Nat} {P : (Fin n → W) → Prop} {φ : SetTheorySemisentence n}
    (defined : Defined P φ) (v : Fin n → W) : P v ↔ P (w.classMap ∘ v) :=
  (defined.iff v).symm.trans ((w.classMap_elementary φ v).trans (defined.iff _))

variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Witness.classMap_function (w : Witness height κ lower X U graph)
    {f D B : W} (fn : f ∈ (B ^ D : W)) :
    w.classMap f ∈ (w.classMap B ^ w.classMap D : W) := by
  have h := (w.classMap_preserves_defined functionGraph_defines ![f,B,D]).mp fn
  exact h

theorem Witness.classMap_entry (w : Witness height κ lower X U graph)
    {f a b : W} (edge : (⟨a,b⟩ₖ : W) ∈ f) :
    (⟨w.classMap a,w.classMap b⟩ₖ : W) ∈ w.classMap f := by
  have h := (w.classMap_preserves_defined at_defines ![f,a,b]).mp edge
  exact h

private def coveredRead (p c q a b : W) : Prop :=
  ∃ x y : W, (⟨x,a⟩ₖ : W) ∈ p ∧ (⟨x,y⟩ₖ : W) ∈ c ∧ (⟨y,b⟩ₖ : W) ∈ q

private theorem coveredRead_definable (p c q : W) : ℒₛₑₜ-relation[W] (coveredRead p c q) := by
  refine ⟨“a b. ∃ x y, !(Rewriting.emb atDef) &p x a ∧
    !(Rewriting.emb atDef) &c x y ∧ !(Rewriting.emb atDef) &q y b”, fun v => ?_⟩
  simp [coveredRead, at_defines.iff, Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def,
    -Subtype.forall, -Subtype.exists]

set_option maxRecDepth 2000 in
theorem Witness.covered_restriction (w : Witness height κ lower X U graph)
    (closed : ∀ α < w.heightOrdinal.toOrdinal, α.succ < w.heightOrdinal.toOrdinal) (p : Representative X) :
    ∃ T g, RelativeConstructible X g ∧ Restricts X U (range p.graph.val) T g := by
  obtain ⟨g, known, restriction⟩ := w.carrier_graph_constructible closed
  let c : W := ⟨g,known⟩
  let q := w.classMap p.graph
  let D := range p.graph
  let B := w.classMap D
  have fixed : w.classMap C = C := Subtype.ext (w.classMap_value C w.fixesCarrier)
  have qFn : q ∈ (B ^ C : W) := by
    have h := w.classMap_function p.class_function
    rwa [fixed] at h
  have actual {a b : W} (h : coveredRead p.graph c q a b) : b = w.classMap a := by
    obtain ⟨x,y,xAt,lifted,yAt⟩ := h
    have hx := (mem_of_mem_functions p.class_function xAt).1
    have carrier : y = w.classMap x := Subtype.ext
      (w.classMap_value x ((restriction.map_iff hx).mpr ((class_entry_iff c x y).mp lifted))).symm
    have aAt := w.classMap_entry xAt
    rw [carrier] at yAt
    have inside : w.classMap x ∈ C := (mem_of_mem_functions qFn aAt).1
    exact (exists_unique_of_mem_function qFn (w.classMap x) inside).unique yAt aAt
  have finds (a : W) (inside : a ∈ D) : w.classMap a ∈ B ∧ coveredRead p.graph c q a (w.classMap a) := by
    obtain ⟨x, edge⟩ := mem_range_iff.mp inside
    have hx := (mem_of_mem_functions p.class_function edge).1
    have yAt := w.classMap_entry edge
    exact ⟨(mem_of_mem_functions qFn yAt).2, x, w.classMap x, edge,
      (class_entry_iff c x (w.classMap x)).mpr ((restriction.map_iff hx).mp (w.classMap_at x)), yAt⟩
  have total (a : W) (ha : a ∈ D) :
      ∃! b, b ∈ B ∧ coveredRead p.graph c q a b :=
    ⟨w.classMap a, finds a ha, fun _ h => actual h.2⟩
  obtain ⟨f, fFn, lookup⟩ := functionFromRelation (coveredRead_definable p.graph c q) total
  have span := class_range_val p.graph
  have fn : f.val ∈ B.val ^ range p.graph.val := span ▸ (class_function_iff f D B).mp fFn
  refine ⟨B.val, f.val, f.property, fn, fun a ha b => ?_⟩
  let x : W := ⟨a,class_mem D.property (span.symm ▸ ha)⟩
  have hx : x ∈ D := show a ∈ D.val from span.symm ▸ ha
  constructor
  · intro e
    let y : W := ⟨b,(class_pair_components f e).2⟩
    have name : y = w.classMap x :=
      actual ((lookup x y).mp ((class_entry_iff f x y).mpr e)).2.2
    exact Eq.mpr (congrArg (MapAt X U a) (congrArg (fun t : W => t.val) name)) (w.classMap_at x)
  · intro e
    have hit := finds x hx
    have edge := (class_entry_iff f x (w.classMap x)).mp
      ((lookup x (w.classMap x)).mpr ⟨hx,hit.1,hit.2⟩)
    have eq : (w.classMap x).val = b := w.classMap_value x e
    exact Eq.mp (congrArg (fun t : V => (⟨a,t⟩ₖ : V) ∈ f.val) eq) edge

end OpenTuring.Theory.I0
