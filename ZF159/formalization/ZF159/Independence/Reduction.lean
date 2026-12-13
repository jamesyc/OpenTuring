module
public import ZF159.Search.Schedule
public import ZF159.Independence.Sentence
public import ZF159.Machine.Internal
public import OpenTuring.Calculus.GuardedHull.Refutation
public import OpenTuring.Theory.ZF.ORear.CheckerToCGB2
public import OpenTuring.Theory.ZF.InterpretedHistory
public import OpenTuring.Theory.ZF.Independence.CraigRefutation

@[expose] public section
namespace ZF159
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open OpenTuring.Calculus OpenTuring.Internal OpenTuring.SetTheory.Arithmetic
open OpenTuring.OmegaInterpretation OpenTuring.Halting OpenTuring.Logic.Membership
open OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelTransfer
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Theory.ZF.ORear
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure

/-- Compile a refutation in the same model that contains its proof code. -/
theorem compile_refutation {A : Type} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (h : D.val.Evalb ![(1 : A)]) : Model.Produces (1 : A) := by
  let : PAModel A := OpenTuring.Arithmetic.NativePA.model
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
  let : PAModel A := OpenTuring.Arithmetic.NativePA.model
  have pa := pam_models_PA (M := A)
  obtain ⟨u,large,wins⟩ := Model.winning (compile_refutation h)
  have stop : ArithRMHalts (PAM A) program (ArithRMState.ofNat (PAM A) initial) := by
    by_contra no
    exact Model.renewal_halts large wins (Model.initial_avoids no)
  exact OpenTuring.Theory.ZF.FoundationOmega.history_of_interpreted_run V
    ((internal_iff_register pa).mpr stop)

theorem negative_of_consistent (consistent : OpenTuring.Theory.ZF.Consistent) :
    ¬ OpenTuring.Theory.ZF.Provable (Neg H159) :=
  OpenTuring.Theory.ZF.unprovable_neg_of_checker_implication
    (fun V _ _ _ s h => (reads_history _ s).mpr (history_of_refutation V h)) consistent

end ZF159
