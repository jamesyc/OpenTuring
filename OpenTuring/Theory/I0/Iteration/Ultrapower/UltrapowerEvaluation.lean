module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassElementarity
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerTransitive

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)

open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {height κ W X U graph : V}

local notation "Point" => ConstructiblePoint X
local notation "E" => (fun (a b : Point) => a ∈ b)

private theorem Representative.admissible (f : Representative X) : Admissible X f.graph.val :=
  (representative_eval X _).mpr ⟨f, rfl⟩

private theorem Witness.representative_value_exists (w : Witness height κ W X U graph) (f : Representative X) :
    ∃! y, RelativeConstructible X y ∧ ValueAt X U f.graph.val y :=
  ((realizes_ultrapower_eval X U).mp w.collapse).1 _ f.admissible

/-- Evaluate a representative using the transitive collapse from the
actual I₀ witness. -/
noncomputable def Witness.ultrapowerValue (w : Witness height κ W X U graph) (f : Representative X) : Point :=
  let found := (w.representative_value_exists f).exists
  ⟨Classical.choose found, (Classical.choose_spec found).1⟩

private theorem Witness.ultrapowerValue_at (w : Witness height κ W X U graph) (f : Representative X) :
    ValueAt X U f.graph.val (w.ultrapowerValue f).val :=
  (Classical.choose_spec (w.representative_value_exists f).exists).2

theorem Witness.ultrapowerValue_onto (w : Witness height κ W X U graph) :
    Function.Surjective w.ultrapowerValue := by
  intro z
  obtain ⟨f, admissible, value⟩ := ((realizes_ultrapower_eval X U).mp w.collapse).2.1 z.val z.property
  obtain ⟨r, rfl⟩ := (representative_eval X f).mp admissible
  exact ⟨r, Subtype.ext ((w.representative_value_exists r).unique
    ⟨(w.ultrapowerValue r).property, w.ultrapowerValue_at r⟩ ⟨z.property, value⟩)⟩

variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem Witness.ultrapowerValues_compare (w : Witness height κ W X U graph) (f g : Representative X) :
    (w.ultrapowerValue f = w.ultrapowerValue g ↔ EqualModulo U f g) ∧
    (w.ultrapowerValue f ∈ w.ultrapowerValue g ↔ MemberModulo U f g) := by
  have filter := (ultrafilter_eval X U).mp w.ultrafilter
  have same := (((realizes_ultrapower_eval X U).mp w.collapse).2.2 _ _ f.admissible g.admissible
    _ _ (w.ultrapowerValue_at f) (w.ultrapowerValue_at g)).2.2
  exact ⟨Subtype.ext_iff.trans (same.1.trans ((quotient_equal_code filter f g).trans (quotient_equal filter f g))),
    same.2.trans ((quotient_member_code filter f g).trans (quotient_member filter f g))⟩

private theorem Witness.ultrapowerValue_constant (w : Witness height κ W X U graph) (x : Point) :
    w.ultrapowerValue (Representative.constant x) = w.classMap x := by
  have atX := (embedding_at_eval x _).mp (w.classMap_at x)
  exact Subtype.ext ((w.representative_value_exists (Representative.constant x)).unique
    ⟨(w.ultrapowerValue (Representative.constant x)).property, w.ultrapowerValue_at _⟩
    ⟨(w.classMap x).property, atX⟩)

private noncomputable def doubletonRepresentative (f g : Representative X) : Representative X :=
  Representative.ofDefinable (fun t => doubleton (f.value t) (g.value t))
    (Language.DefinableFunction₂.comp (F := doubleton) f.value_defined g.value_defined)

private theorem doubletonRepresentative_value (f g : Representative X) (t : Point) (inside : t.val ∈ X) :
    (doubletonRepresentative f g).value t = doubleton (f.value t) (g.value t) :=
  Representative.ofDefinable_value _ _ t inside

private theorem Witness.ultrapowerValue_doubleton (w : Witness height κ W X U graph) (f g : Representative X) :
    w.ultrapowerValue (doubletonRepresentative f g) = doubleton (w.ultrapowerValue f) (w.ultrapowerValue g) := by
  have filter := (ultrafilter_eval X U).mp w.ultrafilter
  apply mem_ext_iff.mpr
  intro z
  obtain ⟨r, rfl⟩ := w.ultrapowerValue_onto z
  rw [(w.ultrapowerValues_compare r (doubletonRepresentative f g)).2, mem_doubleton_iff,
    (w.ultrapowerValues_compare r f).1, (w.ultrapowerValues_compare r g).1]
  have leftDef : ℒₛₑₜ-predicate (fun t => r.value t = f.value t) :=
    Language.DefinableRel.comp (P := Eq) r.value_defined f.value_defined
  refine Iff.trans ?_ (large_or filter leftDef)
  apply large_congr_on_carrier filter
  intro t ht
  rw [doubletonRepresentative_value f g t ht, mem_doubleton_iff]

private noncomputable def pairRepresentative (f g : Representative X) : Representative X :=
  doubletonRepresentative (doubletonRepresentative f f) (doubletonRepresentative f g)

private theorem kpair_as_doubletons (x y : Point) :
    (⟨x, y⟩ₖ : Point) = doubleton (doubleton x x) (doubleton x y) := by
  change ({{x}, {x, y}} : Point) = _
  rw [pair_eq_doubleton ({x} : Point) ({x, y} : Point), pair_eq_doubleton x y, singleton_def]

private theorem pairRepresentative_value (f g : Representative X) (t : Point) (within : t.val ∈ X) :
    (pairRepresentative f g).value t = (⟨f.value t, g.value t⟩ₖ : Point) := by
  simp only [pairRepresentative, doubletonRepresentative_value, within, kpair_as_doubletons]

private theorem Witness.ultrapowerValue_pair (w : Witness height κ W X U graph) (f g : Representative X) :
    w.ultrapowerValue (pairRepresentative f g) = (⟨w.ultrapowerValue f, w.ultrapowerValue g⟩ₖ : Point) := by
  simp only [pairRepresentative, w.ultrapowerValue_doubleton, kpair_as_doubletons]

private noncomputable def identityRepresentative : Representative X :=
  Representative.ofDefinable (fun x => x) (by definability)

private theorem identityRepresentative_value (t : Point) (inside : t.val ∈ X) :
    (identityRepresentative (X := X)).value t = t :=
  Representative.ofDefinable_value _ _ t inside

/-- The collapsed identity is in the fixed carrier, and evaluating
the image of a graph there gives its collapsed representative value. -/
theorem Witness.ultrapower_evaluation_point (w : Witness height κ W X U graph) :
    ∃ seed : Point, seed ∈ basePoint X ∧
      ∀ f : Representative X, At E (w.classMap f.graph) seed (w.ultrapowerValue f) := by
  have filter := (ultrafilter_eval X U).mp w.ultrafilter
  let C := basePoint X
  let index := identityRepresentative (X := X)
  have fixed : w.classMap C = C := w.classMap_carrier
  refine ⟨w.ultrapowerValue index, ?_, fun f => ?_⟩
  · have inside : MemberModulo U index (Representative.constant C) := by
      refine ⟨X, filter.1, fun t ht => ?_⟩
      change index.value t ∈ (Representative.constant C).value t
      have atIndex : index.value t = t := identityRepresentative_value t ht
      rw [atIndex, Representative.constant_value _ _ ht]
      exact ht
    have read := (w.ultrapowerValues_compare index (Representative.constant C)).2.mpr inside
    rwa [w.ultrapowerValue_constant, fixed] at read
  · have edge : MemberModulo U (pairRepresentative index f) (Representative.constant f.graph) := by
      refine ⟨X, filter.1, fun t ht => ?_⟩
      change (pairRepresentative index f).value t ∈ (Representative.constant f.graph).value t
      have atIndex : index.value t = t := identityRepresentative_value t ht
      rw [pairRepresentative_value _ _ t ht, atIndex, Representative.constant_value _ _ ht]
      exact (at_iff_mem_kpair _ _ _).mp ((class_at_iff f.graph t (f.value t)).mpr
        ((f.value_at t (f.value t) ht).mp rfl))
    have read := (w.ultrapowerValues_compare (pairRepresentative index f) (Representative.constant f.graph)).2.mpr edge
    rw [w.ultrapowerValue_pair, w.ultrapowerValue_constant] at read
    exact (at_iff_mem_kpair _ _ _).mpr read

end OpenTuring.Theory.I0.Iteration
