module
public import ZF159.Search.Nonhalting
public import ZF159.Independence.Sentence
public import ZF159.Machine.Internal
public import ZF159.Independence.Reduction

@[expose] public section
namespace ZF159
open OpenTuring.Theory.ZF

/-- A derivation of the closed machine sentence would give a genuine
blank-tape halt, contradicting the register invariant. -/
theorem unprovable_halting_sentence : ¬ Provable H159 :=
  fun proof => nonhalting (halts_of_provable proof)

/-- The standard cumulative hierarchy discharges the consistency premise
of the syntactic second-incompleteness argument in the metatheory. -/
theorem unprovable_nonhalting_sentence :
    ¬ Provable (OpenTuring.Logic.Membership.Neg H159) :=
  negative_of_consistent (OpenTuring.Logic.Membership.Theory.consistent_of_model
    (fun x y : ZFSet.{0} => x ∈ y) Axiom ⟨∅⟩ standardModel)

theorem two_sided_independence :
    ¬ Provable H159 ∧ ¬ Provable (OpenTuring.Logic.Membership.Neg H159) :=
  ⟨unprovable_halting_sentence,unprovable_nonhalting_sentence⟩

end ZF159
