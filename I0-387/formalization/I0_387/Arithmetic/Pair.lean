module
public import I0_387.Arithmetic.Loops
public import OpenTuring.Encoding.Pairing.ModelDecode


/-! The seven-row Cantor pairing loop. The conservation argument is the
model-valued invariant used in upstream ArithmeticPair, with the literal
387 trace interpreter and no dependence on the 469 register layout. -/
@[expose] public section
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program Closed)
open I0_387Native.Physical OpenTuring.Internal OpenTuring.Arithmetic.Machine.Offset
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

structure PairRows (p : Program Nat Nat) (entry exit a b out : Nat) where
  first : Nat
  second : Nat
  test : Nat
  move : Nat
  credit : Nat
  finish : Nat
  debit : p entry = some (.dec b test first)
  incA : p first = some (.inc a second)
  incOut : p second = some (.inc out entry)
  guard : p test = some (.dec a exit move)
  transfer : p move = some (.dec a finish credit)
  back : p credit = some (.inc b move)
  bump : p finish = some (.inc out entry)

noncomputable def paired (a b out : Nat) (s : Store V) : Store V :=
  OpenTuring.Store.set (OpenTuring.Store.set (OpenTuring.Store.set s a 0) b 0) out (s out + cantor (s a) (s b))

private theorem zero_case_defined (x : V) (f : V → V) (defined : 𝚺ᴬ₁-Function₁[V] f) :
    𝚺ᴬ₁-Function₁[V] (fun j => if j = 0 then x else f j) := by
  change 𝚺ᴬ₁.Definable (V := V) (fun v : Fin 2 → V => v 0 = if v 1 = 0 then x else f (v 1))
  have graph : (fun v : Fin 2 → V => v 0 = if v 1 = 0 then x else f (v 1)) =
      (fun v : Fin 2 → V => (v 1 = 0 ∧ v 0 = x) ∨ (v 1 ≠ 0 ∧ v 0 = f (v 1))) := by
    funext v
    apply propext
    by_cases zero : v 1 = 0 <;> simp [zero]
  rw [graph]
  definability

set_option maxHeartbeats 600000 in
theorem At.pair {nodes : List (Nat × Nat)} {p : Program Nat Nat}
    (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
    {start : V} {s : Store V} {entry exit a b out : Nat}
    (h : At nodes start entry s) (rows : PairRows p entry exit a b out)
    (ab : a ≠ b) (ao : a ≠ out) (bo : b ≠ out) :
    At nodes start exit (paired a b out s) := by
  let count := s a + s b
  let total := s out + cantor (s a) (s b)
  let states (j : V) (i : Nat) : V :=
    if j = 0 then s i else if i = a then 0 else if i = b then count - j
    else if i = out then total - cantor 0 (count - j) else s i
  let fill (r : Nat → V) :=
    OpenTuring.Store.set (OpenTuring.Store.set (OpenTuring.Store.set r b 0) a (r a + r b)) out (r out + r b)
  have initial : states 0 = s := by funext i; simp [states]
  have graphs (i : Nat) : 𝚺ᴬ₁-Function₁[V] (fun j => states j i) := by
    by_cases ia : i = a <;> by_cases ib : i = b <;> by_cases io : i = out <;>
      simp only [states,ia,ib,io,ite_true,ite_false] <;> apply zero_case_defined <;> definability
  have unchanged (j : V) (i : Nat) (ia : i ≠ a) (ib : i ≠ b) (io : i ≠ out) :
      states j i = s i := by simp [states, ia, ib, io]
  have sum (j : V) : states j a + states j b = count - j := by
    by_cases zero : j = 0 <;> simp [states, count, zero, ab.symm]
  have conservation (j : V) (fitsClock : j ≤ count) : states j out + cantor (states j a) (states j b) = total := by
    by_cases zero : j = 0
    · simp [states, total, zero]
    · have trimmed : count - j < count :=
        (lt_add_of_pos_right _ (pos_iff_ne_zero.mpr zero)).trans_eq (sub_add_self_of_le fitsClock)
      have smaller : cantor 0 (count - j) < cantor (s a) (s b) :=
        cantor_diagonal_lt 0 (count - j) (s a) (s b) (by simpa only [zero_add, count] using trimmed)
      have enough : cantor 0 (count - j) ≤ total := le_trans (le_of_lt smaller) (by simp [total])
      simpa only [states, ite_eq_right zero, ao.symm, bo.symm, ab.symm, ite_true, ite_false] using sub_add_self_of_le enough
  have cycle (j : V) (more : j < count) (here : At nodes start entry (states j)) :
      At nodes start entry (states (j + 1)) := by
    let remaining := count - (j + 1)
    let before := states j
    let debit := OpenTuring.Store.set (fill before) a remaining
    let shifted := OpenTuring.Store.set (OpenTuring.Store.set debit a 0) b (debit b + debit a)
    have value : count - j = remaining + 1 := by
      simpa only [remaining, add_zero, zero_add] using (sub_succ_add_succ more (0 : V)).symm
    have positive : fill before a = remaining + 1 := by simpa [fill, before, OpenTuring.Store.set, ab, ao, sum j] using value
    have fillRun : At nodes start rows.test (fill before) := here.duplicate closed rows.debit rows.incA rows.incOut ab.symm bo ao
    have spent : At nodes start rows.move debit := fillRun.decrement_positive closed rows.guard positive
    have moved : At nodes start rows.finish shifted := spent.transfer closed rows.transfer rows.back ab
    have returned := moved.increment closed rows.bump
    have oldTotal := conservation j (le_of_lt more)
    have pairValue : cantor (before a) (before b) = before b + 1 + cantor 0 remaining :=
      cantor_descend ((sum j).trans value)
    change before out + cantor (before a) (before b) = total at oldTotal
    rw [pairValue] at oldTotal
    have residual : total - cantor 0 remaining = before out + before b + 1 := by
      apply sub_remove_left
      rw [← oldTotal]
      ac_rfl
    have nonzero : j + 1 ≠ 0 := by simp
    have shiftedA : shifted a = 0 := by simp [shifted, OpenTuring.Store.set, ab]
    have shiftedB : shifted b = remaining := by
      simp [shifted, debit, fill, OpenTuring.Store.set, ab, ab.symm, ao, bo]
    have shiftedOut : shifted out = before out + before b := by
      simp [shifted, debit, fill, OpenTuring.Store.set, ao.symm, bo.symm]
    have exactRegisters : OpenTuring.Store.set shifted out (shifted out + 1) = states (j + 1) := by
      funext i
      by_cases ia : i = a
      · subst i
        simp [OpenTuring.Store.set, states, nonzero, ao, shiftedA]
      by_cases ib : i = b
      · subst i
        simp [OpenTuring.Store.set, states, nonzero, ab.symm, bo, shiftedB, remaining]
      by_cases io : i = out
      · subst i
        simp [OpenTuring.Store.set, states, nonzero, ao.symm, bo.symm, shiftedOut, residual, remaining]
      have beforeSame : before i = s i := unchanged j i ia ib io
      simp [OpenTuring.Store.set, shifted, debit, fill, states, ia, ib, io, beforeSame, nonzero]
    exact exactRegisters ▸ returned
  have arrived := At.repeat_at (limit := count) states graphs (initial.symm ▸ h) cycle _ (le_refl _)
  let final := states count
  have sumZero : final a + final b = 0 := by rw [sum count, Arithmetic.sub_self]
  have aZero : final a = 0 := (add_eq_zero.mp sumZero).1
  have bZero : final b = 0 := (add_eq_zero.mp sumZero).2
  have outTotal : final out = total := by
    have invariant : final out + cantor (final a) (final b) = total := conservation count (le_refl _)
    simpa only [aZero, bZero, cantor_zero, add_zero] using invariant
  have collected : At nodes start rows.test (fill final) := arrived.duplicate closed rows.debit rows.incA rows.incOut ab.symm bo ao
  have atZero : fill final a = 0 := by simp [fill, OpenTuring.Store.set, ab, ao, aZero, bZero]
  have output : fill final = paired a b out s := by
    funext i
    by_cases ia : i = a
    · subst i
      simp [fill, paired, OpenTuring.Store.set, ao, ab, aZero, bZero]
    by_cases ib : i = b
    · subst i
      simp [fill, paired, OpenTuring.Store.set, bo, ab.symm]
    by_cases io : i = out
    · subst i
      simp [fill, paired, OpenTuring.Store.set, outTotal, bZero, total]
    have finalSame : final i = s i := unchanged count i ia ib io
    simp [fill, paired, OpenTuring.Store.set, ia, ib, io, finalSame]
  exact output ▸ collected.decrement_zero closed rows.guard atZero

end I0_387Native.Program
