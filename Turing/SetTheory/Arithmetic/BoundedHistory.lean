module
public import Turing.SetTheory.Arithmetic.OmegaPresentation
public import Turing.SetTheory.BinaryBounds
public import Turing.Arithmetic.Model.BinaryHistory.Bounded

@[expose] public section
namespace Turing.SetTheory.Arithmetic.OmegaPresentation
open _root_.FirstOrder _root_.FirstOrder.Language Turing.Arithmetic.Model
open Turing.Arithmetic.Model.BinaryHistory Turing.Machine.Binary.Terminal
open Turing.Logic.Membership (eval)

variable {V : Type u} {E : V → V → Prop} {A : Type} [L_arith.Structure A]
    (I : OmegaPresentation A E)
include I

/-- A standard bound reflects through any interpreted PA carrier, even if
other internal natural numbers are nonstandard. -/
theorem eval_boundedHalt (pa : A ⊨ PA) {n : Nat} [NeZero n] (M : TM n) (b : Nat)
    (s : Nat → V) :
    eval E (boundedHalt M b).formula s ↔ ∃ k ≤ b, (M.steps k Config.init).state = none :=
  (I.sentenceGraph_correct (haltsWithin M b) s).trans (haltsWithin_iff pa M b)

end Turing.SetTheory.Arithmetic.OmegaPresentation
