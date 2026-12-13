module
public import OpenTuring.SetTheory.Coding.FormulaArguments
public import OpenTuring.SetTheory.Coding.AssignmentTuples

/-! Transfer finite argument tuples through a coded map. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.Coding.FormulaWords
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode OpenTuring.SetTheory.Coding.SetAssignments
open OpenTuring.OmegaInterpretation
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (x y : V) => x ∈ y)

theorem MatchesArguments.readsTuple {d j first second : V} {n : Nat}
    {f : Domain E d → Domain E d} (graph : Encodes E d j f) {v : Fin n → Domain E d}
    (args : MatchesArguments first v) (images : MatchesArguments second (f ∘ v)) :
    ReadsTuple j first second := by
  refine ⟨images.tuple.1, images.tuple.2.1.trans args.tuple.2.1.symm, ?_⟩
  intro i inside
  obtain ⟨slot, rfl⟩ := mem_ofNat_iff.mp (args.tuple.2.1 ▸ inside)
  have left : znth first (slot.val : V) = (v slot.rev).val := by
    simpa only [Fin.rev_rev] using args.reads slot.rev
  have right : znth second (slot.val : V) = (f (v slot.rev)).val := by
    simpa only [Fin.rev_rev, Function.comp_apply] using images.reads slot.rev
  rw [left, right]
  exact (graph.at_iff (v slot.rev) _).mpr rfl

end OpenTuring.SetTheory.Coding.FormulaWords
