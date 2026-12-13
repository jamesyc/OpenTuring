module
public import ZF155.Independence.Sentence
public import ZF155.Machine.Internal
public import ZF155.Search.Winning
public import OpenTuring.Calculus.GuardedHull.Refutation
public import OpenTuring.Theory.ZF.ORear.CheckerToCGB2
public import OpenTuring.Theory.ZF.InterpretedHistory
public import OpenTuring.Theory.ZF.Independence.CraigRefutation

/-! In each ZF model, take a compact refutation to a CGB2 proof and
compile it directly to a winning word in the model's arithmetic. -/
@[expose] public section
namespace ZF155

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open OpenTuring.Halting OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.Membership

open OpenTuring.RegisterMachine.ModelTransfer OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Theory.ZF.ORear
open OpenTuring.Calculus
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure

theorem compile_refutation {A : Type} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (h : D.val.Evalb ![(1 : A)]) : Model.Produces (1 : A) := by
  let : PAModel A := OpenTuring.Arithmetic.NativePA.model
  exact GuardedHull.World.Embedding.refutation Model.rules Model.produces_defined
    (checker_to_cgb2 h)

private theorem history_of_word
    (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (wins : ∃ x : arithmeticTranslation.Model V, Dispatch.Wins x) :
    let E := fun x y : V => x ∈ y
    HaltingHistory E (BinaryStep E Fin.val machine.partialTable)
      (BlankStart E 0) (MissingBinaryRow E Fin.val machine.partialTable) := by
  let A := arithmeticTranslation.Model V
  let : PAModel A := OpenTuring.Arithmetic.NativePA.model
  have pa := pam_models_PA (M := A)
  obtain ⟨x,word⟩ := wins
  exact OpenTuring.Theory.ZF.FoundationOmega.history_of_interpreted_run V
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

theorem negative_of_consistent (consistent : OpenTuring.Theory.ZF.Consistent) :
    ¬ OpenTuring.Theory.ZF.Provable (OpenTuring.Logic.Membership.Neg H155) :=
  OpenTuring.Theory.ZF.unprovable_neg_of_checker_implication
    (fun V _ _ _ s h => (reads_history _ s).mpr (history_of_refutation V h)) consistent

end ZF155
