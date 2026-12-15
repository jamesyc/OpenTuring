module

public import OpenTuring.RegisterMachine.ModelMacros

/-! Transfer a proved native finite segment into every PA model.
Only this input segment has standard length; its halting continuation may
have any length represented in the model.
-/

@[expose] public section
namespace OpenTuring.RegisterMachine.ModelMacros.Continuation

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelTransfer

theorem of_native {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
    {R P : Nat} {program : Program (Fin R) (Fin P)}
    {start finish : State (Fin R) (Fin P)} (ran : Macros.Walk program start finish) :
    ModelMacros.Continuation program (ArithRMState.ofNat A start) (ArithRMState.ofNat A finish) := by
  obtain ⟨n, ran⟩ := ran
  induction n generalizing start with
  | zero =>
    simp only [PartialRun.advance_zero, Option.some.injEq] at ran
    subst finish
    exact refl hPA _
  | succ n ih =>
    rw [PartialRun.advance_succ_left] at ran
    cases edge : step program start with
    | none => simp only [edge, Option.bind_none] at ran; contradiction
    | some middle =>
      simp only [edge, Option.bind_some] at ran
      exact (of_step hPA (rmStep_arithRMStep program edge)).trans hPA (ih ran)

end OpenTuring.RegisterMachine.ModelMacros.Continuation
