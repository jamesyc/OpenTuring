module
public import OpenTuring.SetTheory.Coding.FormulaWords
public import Foundation.FirstOrder.SetTheory.Basic.Model
public import Mathlib.Data.Fin.Rev
public import OpenTuring.SetTheory.Omega.NaturalBounds

/-! Represent finite parameter vectors by internal sequence objects. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords

namespace OpenTuring.SetTheory.Coding.FormulaWords

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

abbrev StagePoint (d : V) := {x : V // x ∈ d}

instance stagePointSetStructure (d : V) : SetStructure (StagePoint d) := submodel (U := {x | x ∈ d})

structure MatchesArguments {d : V} {n : Nat} (args : V) (v : Fin n → StagePoint d) : Prop where
  tuple : Tuple d args (n : V)
  reads : ∀ i : Fin n, znth args (i.rev.val : V) = (v i).val

theorem matching_arguments_exist {d : V} {n : Nat} (v : Fin n → StagePoint d) :
    ∃ args, MatchesArguments args v := by
  let contents (i : Fin n) := (v i.rev).val
  let args := vecToSeq contents
  have seq : Seq args := vecToSeq_seq contents
  have length : lh args = (n : V) := lh_vecToSeq contents
  have read (i : Fin n) : znth args (i.val : V) = (v i.rev).val :=
    seq.znth_eq_of_mem (mem_vectoSeq contents i)
  refine ⟨args, ⟨seq, length, ?_⟩, fun i => by simpa only [Fin.rev_rev] using read i.rev⟩
  intro x member
  obtain ⟨i, entry⟩ := mem_range_iff.mp member
  have pos : i ∈ (n : V) := length ▸ seq.lt_lh_of_mem entry
  obtain ⟨slot, rfl⟩ := mem_ofNat_iff.mp pos
  have eq := (seq.znth_eq_of_mem entry).symm.trans (read slot)
  exact eq.symm ▸ (v slot.rev).property

theorem MatchesArguments.append {d args : V} {n : Nat} {v : Fin n → StagePoint d}
    (previous : MatchesArguments args v) (value : StagePoint d) :
    MatchesArguments (args ⁀' value.val) (Fin.cases value v) := by
  have tuple := previous.tuple.append value.property
  have length : succ (n : V) = ((n + 1 : Nat) : V) := (num_succ_def n).symm
  rw [length] at tuple
  refine ⟨tuple, ?_⟩
  have sequence := previous.tuple.1
  have new := sequence.seqCons value.val
  intro i
  cases i using Fin.cases with
  | zero =>
    have eq : ((Fin.rev (0 : Fin (n + 1))).val : V) = lh args := by
      rw [Fin.rev_zero, Fin.val_last, previous.tuple.2.1]
    rw [eq]
    exact new.znth_eq_of_mem (Seq.mem_seqCons args value.val)
  | succ i =>
    have eq : ((Fin.rev i.succ).val : V) = (i.rev.val : V) := by rw [Fin.rev_succ]; rfl
    have earlier : (i.rev.val : V) ∈ lh args :=
      previous.tuple.2.1.symm ▸ ofNat_mem_of_lt i.rev.isLt
    rw [eq]
    exact (new.znth_eq_of_mem ((Seq.mem_seqCons_iff_of_lt earlier).mpr (sequence.znth earlier))).trans
      (previous.reads i)

end OpenTuring.SetTheory.Coding.FormulaWords
