module
import FutureConsumer.Literal
import OpenTuring.Logic.AxiomSet
import OpenTuring.Logic.Membership.Extensions
import OpenTuring.SetTheory.Arithmetic.BoundedHistory
import OpenTuring.Theory.ZF.FoundationModels
import OpenTuring.Theory.ZF.FoundationOmega

set_option warningAsError true

namespace FutureConsumer
open OpenTuring.Logic OpenTuring.Logic.Membership
open OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Theory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

private def target (extra : Membership.Sentence) : Membership.Theory :=
  AxiomSet.adjoin ZF.Axiom extra.formula

theorem zf_target_iff {V : Type u} (E : V → V → Prop) (extra : Membership.Sentence) :
    Membership.Theory.AssignmentValid (target extra) E ↔
      ZF.Model E ∧ ∀ env, Membership.eval E extra.formula env :=
  Membership.Theory.assignmentValid_adjoin_iff _ _ _

-- These are arbitrary ZF+extra models, not the standard universe or a tested trace.
-- The PA arithmetic carrier is constructed by interpreting internal omega.
theorem read_in_ZF_extension {V : Type} [SetStructure V] [Nonempty V] (extra : Membership.Sentence)
    (h : Membership.Theory.AssignmentValid (target extra) (fun x y : V => x ∈ y))
    (env : Nat → V) :
    Membership.eval (fun x y : V => x ∈ y) (boundedHalt literal 3).formula env ∧
      ¬ Membership.eval (fun x y : V => x ∈ y) (boundedHalt literal 2).formula env := by
  let E := fun x y : V => x ∈ y
  have zf := ((zf_target_iff E extra).mp h).1
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ZF.models_foundationZF_of_satisfiesZF zf
  let I := ZF.FoundationOmega.presentation V
  have pa := ZF.FoundationOmega.peano V zf
  exact ⟨(I.eval_boundedHalt pa literal 3 env).mpr ⟨3, le_rfl, nativeStops⟩,
    fun tooSoon => beforeStop ((I.eval_boundedHalt pa literal 2 env).mp tooSoon)⟩

section
open _root_.FirstOrder _root_.FirstOrder.Language

-- Independent syntax, same model's internal naturals, for all standard bounds.
theorem cross_reading {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (bound : Nat) (env : Nat → V) :
    Membership.eval (fun x y : V => x ∈ y) (boundedHalt literal bound).formula env ↔
      ZF.FoundationOmega.Numbers V ⊨ haltsWithin literal bound :=
  (ZF.FoundationOmega.presentation V).sentenceGraph_correct (haltsWithin literal bound) env
end

end FutureConsumer
