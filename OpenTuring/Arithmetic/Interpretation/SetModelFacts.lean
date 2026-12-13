module
public import OpenTuring.Arithmetic.Interpretation.Facts
public import OpenTuring.Arithmetic.Interpretation.StandardSemantics
public import Foundation.FirstOrder.SetTheory.Basic.Model

/-! Verify the arithmetic interpretation templates by reading their operation
graphs in each model of an equality theory in the membership language. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory

theorem facts_of_total_readings (ι : Interp ℒₛₑₜ) (U : SetTheory) [𝗘𝗤 ℒₛₑₜ ⪯ U]
    (models : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* U],
      ∃ (A : Type) (_ : ORingStructure A) (pr : V → A), ∀ e, Reads ι e pr) : InterpFacts ι U := by
  constructor
  all_goals
    apply SetTheory.complete.{0}
    intro V _ _ _
    obtain ⟨A,structureA,pr,read⟩ := models V
    have onto := (read (Classical.arbitrary V)).surj
    have dom (e x : V) := (read e).dom x
    have eq (e x y : V) := (read e).eq x y
    have zero (e x : V) := (read e).zero x
    have one (e x : V) := (read e).one x
    have add (e x y z : V) := (read e).add x y z
    have mul (e x y z : V) := (read e).mul x y z
    simp only [Semiformula.Evalb.eq_1] at dom eq zero one add mul
    simp [models_iff,dom,eq,zero,one,add,mul]
  all_goals first
    | exact onto _
    | exact fun x y => ⟨_, (onto _).choose_spec.symm⟩
    | intro a b c d e; simp_all
    | intro a b c; simp_all

end OpenTuring.Arithmetic.Interpretation
