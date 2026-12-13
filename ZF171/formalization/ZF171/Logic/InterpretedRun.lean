module
public import OpenTuring.Theory.ZF.InterpretedHistory
public import ZF171.Bridge
public import ZF171.Logic.HaltingSentence

@[expose] public section
namespace ZF171.Logic.OmegaPresentation
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.BinaryHistory OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.Membership.UncheckedSetFormula

theorem internalHalts_of_sigma1 {A : Type} [L_arith.Structure A] {V : Type u} {E : V → V → Prop}
    (I : OmegaPresentation A E) (hPA : A ⊨ PA) (M : OpenTuring.Theory.ZF.Model E)
    (h : A ⊨ sigma1Halts ZF171.Verification.candidate) :
    RunSemantics.InternalHalts E := by
  have hist := OpenTuring.Theory.ZF.FoundationOmega.history_of_sigma1 I hPA M h
  rw [candidate_table] at hist
  apply (haltFormula_eval E (fun _ => I.val (zeroA A))).mp
  rw [H171, eval_finBinaryHalting]
  exact hist

end ZF171.Logic.OmegaPresentation
