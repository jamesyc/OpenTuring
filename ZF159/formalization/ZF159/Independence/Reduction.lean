module
public import ZF159.Search.Schedule
public import ZF159.Independence.Sentence
public import ZF159.Machine.Internal
public import Turing.Calculus.GuardedHull.Refutation
public import Turing.Theory.ZF.ORear.CheckerToCGB2
public import Turing.Theory.ZF.InterpretedHistory
public import Turing.Theory.ZF.Independence.CraigRefutation

@[expose] public section
namespace ZF159
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open Turing.Calculus Turing.Internal Turing.SetTheory.Arithmetic
open Turing.OmegaInterpretation Turing.Halting Turing.Logic.Membership
open Turing.Arithmetic.Model Turing.RegisterMachine.ModelTransfer
open Turing.ClassicalProof.Arithmetic Turing.ClassicalProof.Arithmetic.Internal
open Turing.Theory.ZF.ORear
attribute [local instance] Turing.Arithmetic.NativePA.arithmeticStructure

/-- Compile a refutation in the same model that contains its proof code. -/
theorem compile_refutation {A : Type} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (h : D.val.Evalb ![(1 : A)]) : Model.Produces (1 : A) := by
  let : PAModel A := Turing.Arithmetic.NativePA.model
  exact GuardedHull.World.Embedding.refutation Model.produces_rules Model.produces_defined
    (checker_to_cgb2 h)

/-- Reify the halting trace produced from a refutation in interpreted ZF.
The proof code, the compiler, and the resulting run use the same model. -/
theorem history_of_refutation
    (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (h : D.val.Evalb ![(1 : arithmeticTranslation.Model V)]) :
    let E := fun x y : V => x ∈ y
    HaltingHistory E (BinaryStep E Fin.val machine.partialTable)
      (BlankStart E 0) (MissingBinaryRow E Fin.val machine.partialTable) := by
  let A := arithmeticTranslation.Model V
  let : PAModel A := Turing.Arithmetic.NativePA.model
  have pa := pam_models_PA (M := A)
  obtain ⟨u,large,wins⟩ := Model.winning (compile_refutation h)
  have stop : ArithRMHalts (PAM A) program (ArithRMState.ofNat (PAM A) initial) := by
    by_contra no
    exact Model.renewal_halts large wins (Model.initial_avoids no)
  exact Turing.Theory.ZF.FoundationOmega.history_of_interpreted_run V
    ((internal_iff_register pa).mpr stop)

theorem negative_of_consistent (consistent : Turing.Theory.ZF.Consistent) :
    ¬ Turing.Theory.ZF.Provable (Neg H159) :=
  Turing.Theory.ZF.unprovable_neg_of_checker_implication
    (fun V _ _ _ s h => (reads_history _ s).mpr (history_of_refutation V h)) consistent

end ZF159
