module
public import ZF155.Search.Nonhalting
public import OpenTuring.Search.Coverage.FixedConsumption

/-! The trial counter is added to the unread input. A sufficiently padded
prefix cannot be skipped by this addition, even when some input is left.
All runs here are ordinary natural-number runs. -/
@[expose] public section
namespace ZF155.Schedule
open OpenTuring.Search.Coverage OpenTuring.Calculus.GuardedHull.Native
open OpenTuring.Encoding.Pairing.Cantor

/-- Reachable at the dispatch label, with the next trial number, stack
height and unread input tracked independently. -/
def At (k n p : Nat) : Prop :=
  ∃ w t d h, Walk 20 (clean 0 0 0 0 0 2) 20 (clean w t p 0 d h) ∧ Ready ordinary k n w t h

private theorem advance {k n p : Nat} (lower : 2 ≤ k) (atPC : At k n p) :
    ∃ m q, At (if n = 0 then k+1 else k) m q ∧
      (if n = 0 then fun m q => 2 ≤ m ∧ q = dropFour (p+k) else Next n p) m q := by
  obtain ⟨w,t,d,h,run,ok⟩ := atPC
  obtain ⟨i,s,first,m,w',t',q,d',h',last,ready,post⟩ := cycle p d lower ok
  have one : Walk 20 (clean w t p 0 d h) i s :=
    ⟨1, by
      simpa [OpenTuring.PartialRun.advance, ZF155.state,
        OpenTuring.RegisterMachine.Blocks.Eight.Native.state] using first⟩
  exact ⟨m,q,⟨_,_,_,_,run.trans (one.trans last),ready⟩,post⟩

private theorem natLE (a b : Nat) :
    @LE.le Nat FFL.FirstOrder.Arithmetic.instLE_foundation a b ↔ a ≤ b := by
  change (a = b ∨ a < b) ↔ a ≤ b
  omega

/-- Instantiation on the decoded program. The depth and unread input are
obtained from the checked dispatch trace, including both guard outcomes. -/
theorem laws : FixedConsumption.Laws At where
  initial := ⟨_,_,_,_,Walk.refl _ _,.inl ⟨rfl,rfl,rfl⟩⟩
  restart k p lower run := by
    obtain ⟨m,q,run',post⟩ := advance ((natLE _ _).mp lower) run
    change 2 ≤ m ∧ q = dropFour (p+k) at post
    obtain ⟨hm,rfl⟩ := post
    refine ⟨m,(natLE _ _).mpr hm,?_⟩
    simp only [FixedConsumption.dropFour,OpenTuring.Encoding.Pairing.Cursor.tail,OpenTuring.Internal.cantorRight,
      OpenTuring.Internal.cantorDecode_nat]
    exact (show At (k+1) m (dropFour (p+k)) from run')
  step k n p lower pos run := by
    obtain ⟨m,q,run',post⟩ := advance ((natLE _ _).mp lower) run
    rw [ite_eq_right (Nat.ne_of_gt pos)] at run' post
    refine ⟨m,q,run',?_⟩
    simp only [natLE, FixedConsumption.dropFour,OpenTuring.Encoding.Pairing.Cursor.tail,OpenTuring.Internal.cantorRight,
      OpenTuring.Internal.cantorLeft,OpenTuring.Internal.cantorDecode_nat]
    exact (show Next n p m q from post)

/-- Every input occurs at the actual dispatch label with stack space to spare. -/
theorem every_input (x : Nat) : ∃ k n, 2 ≤ k ∧ x+2 ≤ n ∧ At k n x := by
  have h := FixedConsumption.coverage laws (.inl Nat.lt_wfRel.wf) x
  simp only [natLE] at h
  exact h

end ZF155.Schedule
