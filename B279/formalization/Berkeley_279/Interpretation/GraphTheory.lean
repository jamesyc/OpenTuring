module
public import Berkeley_279.Interpretation.ZFModel
public import OpenTuring.Calculus.CGB2.Semantics.Membership
public import OpenTuring.Logic.Membership.ExtensionModels
public import OpenTuring.Theory.ZF.SchemaScope
public import OpenTuring.Theory.ZF.Deduction
public import OpenTuring.Theory.ZF.FoundationModels

open OpenTuring.Logic.Membership
@[expose] public section

namespace Berkeley_279.GraphTheory
open OpenTuring.Logic.FirstOrder
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- The exact fourth emitted AST, translated to ordinary membership syntax.
This sentence is distinct from the separately specified Berkeley axiom. -/
def sentence : OpenTuring.Logic.Membership.Formula := Source.axiom4.toMembership

theorem sentence_closed : Closed sentence :=
  OpenTuring.Calculus.CGB2.Primitive.Formula.toMembership_closed (by decide +kernel)

theorem eval_sentence {V : Type u} (mem : V → V → Prop) (s : Nat → V) :
    eval mem sentence s ↔ OpenTuring.SetTheory.Graph.GraphSentenceMeaning mem :=
  (Source.axiom4.eval_toMembership mem id s).trans
    (SetTheory.eval_axiom4 mem (fun x y => x ≠ y) s)

def Axiom := OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.ZF.Axiom sentence
def Consistent := OpenTuring.Logic.Membership.Theory.Consistent Axiom

/-- Ordinary syntactic consistency supplies an inhabited model of full ZF
and the exact emitted graph sentence; model existence is not a premise. -/
theorem model_of_consistency (consistent : Consistent) :
    ∃ (V : Type) (mem : V → V → Prop), Nonempty V ∧ Interpretation.Model mem := by
  obtain ⟨V, mem, ⟨listing⟩, zf, graph⟩ :=
    OpenTuring.Logic.Membership.Theory.model_of_adjoin_consistency OpenTuring.Theory.ZF.Axiom
      (fun _ => OpenTuring.Theory.ZF.Axiom.closed) OpenTuring.Theory.ZF.equalityDerivations sentence_closed consistent
  let : Nonempty V := ⟨listing.get 0⟩
  let : SetStructure V := ⟨fun y x => mem x y⟩
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := OpenTuring.Theory.ZF.models_foundationZF_of_satisfiesZF zf
  exact ⟨V, mem, inferInstance,
    Interpretation.model_of_ZF_with_graph ((eval_sentence mem listing.get).mp (graph listing.get))⟩

/-- The exact native numerical calculus is consistent whenever ordinary
ZF plus its emitted graph sentence is syntactically consistent. -/
theorem native_consistent_of_consistent (consistent : Consistent) :
    OpenTuring.Calculus.CGB2.BeforeAX.Consistent Source.extraAxioms := by
  obtain ⟨V, mem, inhabited, model⟩ := model_of_consistency consistent
  let := inhabited
  exact Interpretation.consistent_of_model model

/-- Soundness in the calibrated model gives ordinary syntactic consistency
of ZF together with the literal fourth matrix. -/
theorem consistent_of_model {V : Type} [SetStructure V] [Nonempty V]
    (model : Interpretation.Model (fun x y : V => x ∈ y)) : Consistent := by
  classical
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := Interpretation.canonical_model_is_ZF model
  have zf := OpenTuring.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid V
  have graph := Interpretation.model_has_graphSentence model
  apply OpenTuring.Logic.Membership.Theory.consistent_of_model (fun x y : V => x ∈ y)
    Axiom (inferInstance : Nonempty V)
  exact (OpenTuring.Logic.Membership.Theory.assignmentValid_adjoin_iff OpenTuring.Theory.ZF.Axiom sentence _).mpr
    ⟨zf, fun s => (eval_sentence _ s).mpr graph⟩

end Berkeley_279.GraphTheory
