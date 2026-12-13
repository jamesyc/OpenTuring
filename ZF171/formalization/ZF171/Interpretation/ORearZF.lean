module

public import ZF171.Interpretation.ORearPart
public import ZF171.Interpretation.CGB2Syntax
public import ZF171.Interpretation.FoundationGate

open OpenTuring.Logic.Membership

/-!
# The ordinary ZF model obtained from any O'Rear model

First restrict the membership structure to the class defined by cumulative
stages. Every structured CGB2 axiom holds there. The CGB2 pointed-hull
construction then gives the full ZF model, with Foundation and both
schemas for formulas with arbitrary finite parameter lists.
-/
@[expose] public section

namespace ZF171.HullInterpretation.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.GateModel

variable {V : Type u} (E : V → V → Prop) (M : Model E)

include M in
theorem part_models_cgb2 (p : FOFormula) (hp : CGB2Ax p) (s : Nat → Part E) :
    Holds (Mem E) s p :=
  (holds_decode_toCGB2 (Mem E) (part_extensional E M) s p).mp (coded_axiom_holds E M hp s)

instance partStructure : SetStructure (Part E) := ⟨fun y x => Mem E x y⟩

include M in
theorem part_gate [Nonempty V] : GateHull (Part E) := by
  let _ := part_nonempty E M
  exact Foundation.gateHull (part_models_cgb2 E M)

/-- For every empty marker in the stage domain, Chang's definable
marked-quotient construction gives a model on this explicit carrier. -/
theorem marked_model [Nonempty V] :
    letI := part_nonempty E M
    letI := part_gate E M
    ∀ e : Part E, ∀ he : SetTheory.IsEmpty e, (WFPart (Q he))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  let _ := part_nonempty E M
  let _ := part_gate E M
  exact fun _ he => gate_interprets_zf he

/-- Every ordinary ZF proof is valid on the particular definably
interpreted carrier in each nonempty O'Rear structure. -/
theorem provable_on_marked_model {U : Type} (membership : U → U → Prop) [Nonempty U]
    (mod : Model membership) {p : OpenTuring.Logic.Membership.Formula} (proof : OpenTuring.Theory.ZF.Provable p) :
    letI := part_nonempty membership mod
    letI := part_gate membership mod
    ∀ e : Part membership, ∀ he : SetTheory.IsEmpty e, ∀ s : Nat → WFPart (Q he),
      OpenTuring.Logic.Membership.eval (fun x y : WFPart (Q he) => x ∈ y) p s := by
  let _ := part_nonempty membership mod
  let _ := part_gate membership mod
  intro e he s
  let _ : (WFPart (Q he))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := marked_model membership mod e he
  exact OpenTuring.Logic.Membership.Theory.provable_valid _ (OpenTuring.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid _) proof s

/-- From any nonempty structure satisfying O'Rear's five structured axioms
one obtains a model of the ordinary ZF specified by the challenge. -/
theorem ordinary_model_of_orear {U : Type} (membership : U → U → Prop) [Nonempty U]
    (mod : Model membership) :
    ∃ (W : Type) (mem : W → W → Prop), Nonempty W ∧ OpenTuring.Theory.ZF.Model mem := by
  let _ := part_nonempty membership mod
  exact Foundation.challenge_model_of_cgb2 (part_models_cgb2 membership mod)

/-- The same construction applies when soundness is stated directly
using the original Gödel-coded Hilbert derivations. -/
theorem ordinary_model_of_hilbert {U : Type} (membership : U → U → Prop) [Nonempty U]
    (sound : ∀ c, ConjectureMachines.ZFProvable c →
      ∀ s : Nat → U, Holds membership s (decodeZF c)) :
    ∃ (W : Type) (mem : W → W → Prop), Nonempty W ∧ OpenTuring.Theory.ZF.Model mem :=
  ordinary_model_of_orear membership (model_of_hilbert membership sound)

end ZF171.HullInterpretation.ORear
