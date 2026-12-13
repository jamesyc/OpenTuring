module
public import OpenTuring.Calculus.CGB2.Semantics.Logic
public import Berkeley_279.Source.Verified
public import Berkeley_279.SetTheory.DirectHullSource
@[expose] public section

namespace Berkeley_279.Interpretation
open OpenTuring.Calculus.CGB2.Semantics
open Berkeley_279.Source
open OpenTuring.Calculus.CGB2

/-- A membership structure satisfying the exact decoded gate schema and
all four literal emitted numerical axioms. Existence of this model is an
explicit premise below; no completeness theorem is hidden in the definition. -/
def LiteralValid {V : Type u} (mem : V → V → Prop) : Prop :=
  ∀ p : Formula,
    p = Source.axiom1 ∨ p = Source.axiom2 ∨ p = Source.axiom3 ∨ p = Source.axiom4 →
      ∀ s, p.eval mem (fun x y => x ≠ y) s

def Model {V : Type u} (mem : V → V → Prop) : Prop :=
  GateValid mem ∧ LiteralValid mem

theorem Model.gate {V : Type u} {mem : V → V → Prop} (model : Model mem) : GateValid mem :=
  model.1

theorem Model.literals {V : Type u} {mem : V → V → Prop} (model : Model mem) : LiteralValid mem :=
  model.2

theorem Model.first {V : Type u} {mem : V → V → Prop} (model : Model mem) (s : Nat → V) :
    Source.axiom1.eval mem (fun x y => x ≠ y) s := model.literals _ (.inl rfl) s

theorem Model.second {V : Type u} {mem : V → V → Prop} (model : Model mem) (s : Nat → V) :
    Source.axiom2.eval mem (fun x y => x ≠ y) s := model.literals _ (.inr (.inl rfl)) s

theorem Model.third {V : Type u} {mem : V → V → Prop} (model : Model mem) (s : Nat → V) :
    Source.axiom3.eval mem (fun x y => x ≠ y) s := model.literals _ (.inr (.inr (.inl rfl))) s

theorem Model.fourth {V : Type u} {mem : V → V → Prop} (model : Model mem) (s : Nat → V) :
    Source.axiom4.eval mem (fun x y => x ≠ y) s := model.literals _ (.inr (.inr (.inr rfl))) s

theorem derivation_sound {V : Type u} {mem : V → V → Prop} (model : Model mem)
    {p : Nat} (proof : OpenTuring.Calculus.CGB2.BeforeAX.Derives Source.extraAxioms p) (s : Nat → V) :
    Holds mem s p := by
  induction proof generalizing s with
  | base proof => exact base_sound model.gate proof s
  | «axiom» member =>
    change _ ∈ [Source.axiom4, Source.axiom3, Source.axiom2, Source.axiom1].map Formula.code at member
    obtain ⟨formula, listed, code⟩ := List.mem_map.mp member
    have literal : formula = Source.axiom1 ∨ formula = Source.axiom2 ∨
        formula = Source.axiom3 ∨ formula = Source.axiom4 := by
      simpa [List.mem_cons, or_comm, or_left_comm, or_assoc] using listed
    rw [← code]
    exact (holds_code mem s formula).mpr (model.literals formula literal s)
  | mp implication antecedent ihI ihA => exact (holds_implication mem s _ _).mp (ihI s) (ihA s)
  | gen x proof ih =>
    apply (holds_quantifier mem s x _).mpr
    intro v
    exact ih (OpenTuring.Store.set s x v)

theorem consistent_of_model {V : Type u} [Nonempty V] {mem : V → V → Prop} (model : Model mem) :
    OpenTuring.Calculus.CGB2.BeforeAX.Consistent Source.extraAxioms := by
  intro refutation
  let s : Nat → V := fun _ => Classical.choice ‹Nonempty V›
  exact not_holds_one mem s (derivation_sound model refutation s)

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- The direct-hull ZF theorem applied to canonical decoded numeric
validity. There is no separate native-inequality detection assumption:
its exact interpretation has been established by the decoder lemmas.
The definable GateHull premise is still explicit. -/
theorem model_is_ZF {V : Type} [SetStructure V] [Nonempty V] [OpenTuring.GateModel.GateHull V]
    (model : Model (fun x y : V => x ∈ y)) : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  apply SetTheory.DirectHull.models_ZF_of_three_emitted (fun x y : V => x ≠ y)
    (fun _ _ h => h)
  · intro s; exact model.first s
  · intro s; exact model.second s
  · intro s; exact model.third s

/-- The same original membership relation satisfies the exact displayed
self-coded graph sentence. This does not identify it with Berkeley existence. -/
theorem model_has_graphSentence {V : Type u} [Nonempty V] {mem : V → V → Prop}
    (model : Model mem) : OpenTuring.SetTheory.Graph.GraphSentenceMeaning mem := by
  let s : Nat → V := fun _ => Classical.choice ‹Nonempty V›
  have h := model.fourth s
  exact (SetTheory.eval_axiom4 mem (fun x y : V => x ≠ y) s).mp h

end Berkeley_279.Interpretation
