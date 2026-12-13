module
public import OpenTuring.SetTheory.Arithmetic.BoundedHistory
public import OpenTuring.SetTheory.BinaryPadding
public import OpenTuring.Theory.ZF.FoundationModels
public import OpenTuring.Theory.ZF.FoundationOmega

@[expose] public section
namespace OpenTuring.Theory.ZF
open OpenTuring.Machine.Binary.Terminal OpenTuring.Logic.Membership
open OpenTuring.Logic.Membership.UncheckedSetFormula OpenTuring.SetTheory.Arithmetic

/-- If a nonhalting table has no ZF proof of nonhalting, padding it rules
out every provable standard numerical bound at every larger state count.
The consistency or soundness argument for the witness is supplied separately. -/
theorem numerical_bound_of_unprovable_nonhalting {m n : Nat} [NeZero m] [NeZero n]
    (M : TM m) (runs : ¬ M.Halts)
    (independent : ¬ Provable (Neg (finBinaryHalting M.partialTable 0)))
    (size : m ≤ n) (b : Nat) : ¬ Provable (upperBound n b).formula := by
  intro proof
  apply independent
  apply provable_of_valid_in_zf
  intro V _ _ _ s
  let E := fun x y : V => x ∈ y
  have model := OpenTuring.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid V
  have bound := (reads_upperBound n b E s).mp (Theory.provable_valid E model proof s) (M.pad size)
  intro halt
  have within := bound (eval_finBinaryHalting_pad M size E s halt)
  obtain ⟨k,_,stopped⟩ := ((FoundationOmega.presentation V).eval_boundedHalt
    (FoundationOmega.peano V model) (M.pad size) b s).mp within
  exact runs ((M.halts_pad_iff size).mp ⟨k,stopped⟩)

end OpenTuring.Theory.ZF
