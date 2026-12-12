module
public import ZF155.Independence.Sentence
public import ZF155.Machine.Internal
public import ZF155.Search.Winning
public import Turing.Calculus.GuardedHull.Refutation
public import Turing.Theory.ZF.ORear.CheckerToCGB2
public import Turing.Theory.ZF.InterpretedHistory
public import Turing.Theory.ZF.Independence.CraigRefutation

/-! In each ZF model, take a compact refutation to a CGB2 proof and
compile it directly to a winning word in the model's arithmetic. -/
@[expose] public section
namespace ZF155

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open Turing.Halting Turing.OmegaInterpretation Turing.SetTheory.Arithmetic
open Turing.Logic.Membership

open Turing.RegisterMachine.ModelTransfer Turing.Arithmetic.Model
open Turing.ClassicalProof.Arithmetic Turing.ClassicalProof.Arithmetic.Internal
open Turing.Theory.ZF.ORear
open Turing.Calculus
attribute [local instance] Turing.Arithmetic.NativePA.arithmeticStructure

theorem compile_refutation {A : Type} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (h : D.val.Evalb ![(1 : A)]) : Model.Produces (1 : A) := by
  let : PAModel A := Turing.Arithmetic.NativePA.model
  exact GuardedHull.World.Embedding.refutation Model.rules Model.produces_defined
    (checker_to_cgb2 h)

private theorem history_of_word
    (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (wins : ∃ x : arithmeticTranslation.Model V, Dispatch.Wins x) :
    let E := fun x y : V => x ∈ y
    HaltingHistory E (BinaryStep E Fin.val machine.partialTable)
      (BlankStart E 0) (MissingBinaryRow E Fin.val machine.partialTable) := by
  let A := arithmeticTranslation.Model V
  let : PAModel A := Turing.Arithmetic.NativePA.model
  have pa := pam_models_PA (M := A)
  obtain ⟨x,word⟩ := wins
  exact Turing.Theory.ZF.FoundationOmega.history_of_interpreted_run V
    ((internal_iff_register pa).mpr (Dispatch.halts_of_word Model.blocks word))

/-- A proof code and the resulting history live in the same model.
There is no standardness hypothesis on either length. -/
theorem history_of_refutation
    (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (h : D.val.Evalb ![(1 : arithmeticTranslation.Model V)]) :
    let E := fun x y : V => x ∈ y
    HaltingHistory E (BinaryStep E Fin.val machine.partialTable)
      (BlankStart E 0) (MissingBinaryRow E Fin.val machine.partialTable) :=
  history_of_word V (Model.winning (compile_refutation h))

theorem negative_of_consistent (consistent : Turing.Theory.ZF.Consistent) :
    ¬ Turing.Theory.ZF.Provable (Turing.Logic.Membership.Neg H155) :=
  Turing.Theory.ZF.unprovable_neg_of_checker_implication
    (fun V _ _ _ s h => (reads_history _ s).mpr (history_of_refutation V h)) consistent

end ZF155
