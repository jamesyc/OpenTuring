module

public import OpenTuring.SetTheory.BinaryHistory
public import OpenTuring.SetTheory.StandardArithmetic
public import OpenTuring.Machine.Binary.TapeEncoding
public import OpenTuring.Machine.Binary.Zipper

open OpenTuring.Encoding.Bits


/-! The finite histories internal to the standard membership structure
record exactly the successful transitions of the executable binary machine. -/

@[expose] public section

namespace OpenTuring.SetTheory.Standard

open OpenTuring.Logic.FirstOrder OpenTuring.SetTheory.Arithmetic
open OpenTuring.Machine.Binary OpenTuring.Machine.Binary.TapeEncoding

variable {Q : Type*}

def encodeConfiguration (code : Q ↪ Nat) (c : Configuration Q) :
    Internal.Configuration ZFSet.{0} :=
  ⟨natSet (code c.state), natSet (packHalf c.tape.left), natSet (packHalf c.tape.right₀)⟩

def encodeZipper (code : Q ↪ Nat) (z : Zipper Q) : Internal.Configuration ZFSet.{0} :=
  encodeConfiguration code z.project

private theorem bitCons_packHalf {half : _root_.Turing.ListBlank Bool} {b : Bool} {t : ZFSet.{0}} :
    BitCons memSet b t (natSet (packHalf half)) ↔
      b = half.head ∧ t = natSet (packHalf half.tail) := by
  constructor
  · intro h
    obtain ⟨n, rfl, eq⟩ := bits_value h
    have value := natSet_injective eq
    have digits := packHalf_cons half.head half.tail
    rw [_root_.Turing.ListBlank.cons_head_tail] at digits
    cases hb : b <;> cases hh : half.head <;>
      simp [hb, hh, Bool.toNat] at value digits ⊢ <;>
      first | exact congrArg natSet (show n = packHalf half.tail by omega) | omega
  · rintro ⟨rfl, rfl⟩
    have h := bits_natSet half.head (packHalf half.tail)
    rw [Nat.add_comm, ← packHalf_cons, _root_.Turing.ListBlank.cons_head_tail] at h
    exact h

theorem bitCons_packHalf_iff (half : _root_.Turing.ListBlank Bool) (b : Bool) :
    (∃ t, BitCons memSet b t (natSet (packHalf half))) ↔ b = half.head := by
  simp only [bitCons_packHalf, exists_eq_right]

private theorem bitCons_cons (bit : Bool) (half : _root_.Turing.ListBlank Bool) :
    BitCons memSet bit (natSet (packHalf half)) (natSet (packHalf (half.cons bit))) :=
  bitCons_packHalf.mpr (by simp)

private theorem bitCons_result {b : Bool} {half : _root_.Turing.ListBlank Bool} {r : ZFSet.{0}}
    (h : BitCons memSet b (natSet (packHalf half)) r) :
    r = natSet (packHalf (half.cons b)) := by
  obtain ⟨n, eq, rfl⟩ := bits_value h
  rw [← natSet_injective eq, packHalf_cons, Nat.add_comm]

private theorem move_iff_encode (code : Q ↪ Nat) (c : Configuration Q)
    (b : Bool) (a : Action Q) (t : Internal.Configuration ZFSet.{0}) :
    Internal.Move memSet b a.write
      (match a.direction with | .right => true | .left => false) (code a.next)
      (encodeConfiguration code c) t ↔
    b = c.tape.head ∧ t = encodeConfiguration code ⟨a.next, (c.tape.write a.write).move a.direction.toTape⟩ := by
  rcases c with ⟨q, h, l, r⟩
  rcases a with ⟨w, d, next⟩
  rcases t with ⟨state, left, right⟩
  cases d
  · refine (move_iff memSet b w .left _ _ _).trans ?_
    change Numeral memSet (code next) state ∧
      (∃ tail, BitCons memSet b tail (natSet (packHalf (r.cons h))) ∧
        ∃ bit middle, BitCons memSet bit left (natSet (packHalf l)) ∧
          BitCons memSet w tail middle ∧ BitCons memSet bit middle right) ↔
      b = h ∧ _ = _
    simp only [bitCons_packHalf, _root_.Turing.ListBlank.head_cons, _root_.Turing.ListBlank.tail_cons]
    constructor
    · rintro ⟨hs, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, hm, hr⟩
      obtain rfl := numeral_eq hs
      obtain rfl := bitCons_result hm
      obtain rfl := bitCons_result hr
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, eq⟩
      cases eq
      exact ⟨numeral_natSet _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩,
        bitCons_cons w r, bitCons_cons l.head (r.cons w)⟩
  · refine (move_iff memSet b w .right _ _ _).trans ?_
    change Numeral memSet (code next) state ∧
      (∃ tail, BitCons memSet b tail (natSet (packHalf (r.cons h))) ∧
        BitCons memSet w (natSet (packHalf l)) left ∧ right = tail) ↔ b = h ∧ _ = _
    simp only [bitCons_packHalf, _root_.Turing.ListBlank.head_cons, _root_.Turing.ListBlank.tail_cons]
    constructor
    · rintro ⟨hs, _, ⟨rfl, rfl⟩, hl, rfl⟩
      obtain rfl := numeral_eq hs
      obtain rfl := bitCons_result hl
      exact ⟨rfl, by simp [encodeConfiguration, _root_.Turing.Tape.write, _root_.Turing.Tape.move,
        _root_.Turing.Tape.right₀, _root_.Turing.ListBlank.cons_head_tail]⟩
    · rintro ⟨rfl, eq⟩
      cases eq
      exact ⟨numeral_natSet _, _, ⟨rfl, rfl⟩, bitCons_cons w l,
        congrArg (fun x => natSet (packHalf x)) (_root_.Turing.ListBlank.cons_head_tail r)⟩

theorem binaryStep_iff_step (code : Q ↪ Nat) (table : Transition Q)
    (c : Configuration Q) (t : Internal.Configuration ZFSet.{0}) :
    BinaryStep memSet code table (encodeConfiguration code c) t ↔
      ∃ s, step table c = some s ∧ t = encodeConfiguration code s := by
  constructor
  · rintro ⟨q, b, a, ha, hq, hm⟩
    have eq : q = c.state := code.injective (natSet_injective (numeral_eq hq).symm)
    subst q
    obtain ⟨rfl, rfl⟩ := (move_iff_encode code c b a t).mp hm
    exact ⟨_, by simp [step, ha], rfl⟩
  · rintro ⟨s, hs, rfl⟩
    unfold step at hs
    cases ha : table c.state c.tape.head with
    | none => simp [ha] at hs
    | some a =>
      simp only [ha, Option.map_some, Option.some.injEq] at hs
      subst s
      exact ⟨c.state, c.tape.head, a, ha, numeral_natSet _,
        (move_iff_encode code c _ a _).mpr ⟨rfl, rfl⟩⟩

theorem binaryStep_iff_zipper_step (code : Q ↪ Nat) (table : Transition Q)
    (z : Zipper Q) (t : Internal.Configuration ZFSet.{0}) :
    BinaryStep memSet code table (encodeZipper code z) t ↔
      ∃ w, Zipper.step table z = some w ∧ t = encodeZipper code w := by
  rw [encodeZipper, binaryStep_iff_step, ← Zipper.step_project]
  cases hw : Zipper.step table z <;> simp [encodeZipper]

private def configurationAt (qs ls rs i : ZFSet.{0}) (c : Internal.Configuration ZFSet.{0}) :
    Prop := At memSet qs i c.state ∧ At memSet ls i c.left ∧ At memSet rs i c.right

private theorem configurationAt_unique {qs ls rs dom i : ZFSet.{0}}
    (hq : FunctionOn memSet qs dom) (hl : FunctionOn memSet ls dom)
    (hr : FunctionOn memSet rs dom) (hi : memSet i dom)
    {c d : Internal.Configuration ZFSet.{0}}
    (hc : configurationAt qs ls rs i c) (hd : configurationAt qs ls rs i d) : c = d := by
  rcases c with ⟨q, l, r⟩
  rcases d with ⟨q', l', r'⟩
  obtain rfl := at_unique hq hi hc.1 hd.1
  obtain rfl := at_unique hl hi hc.2.1 hd.2.1
  obtain rfl := at_unique hr hi hc.2.2 hd.2.2
  rfl

/-- The standard interpretation of an internal history is a finite successful
run from the supplied tape to a configuration satisfying the chosen observation. -/
theorem haltingHistory_iff_run (code : Q ↪ Nat) (table : Transition Q) (start : Zipper Q)
    (terminal : Internal.Configuration ZFSet.{0} → Prop) :
    HaltingHistory memSet (BinaryStep memSet code table) (fun _ c => c = encodeZipper code start)
      terminal ↔
      ∃ n z, OpenTuring.PartialRun.advance (Zipper.step table) start n = some z ∧ terminal (encodeZipper code z) := by
  constructor
  · rintro ⟨k, dom, zero, qs, ls, rs, hk, hd, hz, hq, hl, hr, beginRun, transitions, endRun⟩
    obtain ⟨n, rfl⟩ := natObject_value hk
    obtain rfl := empty_eq hz
    have domEq : dom = natSet (n + 1) := succ_eq hd
    subst dom
    have trace (i : Nat) (hi : i ≤ n) :
        ∃ z, OpenTuring.PartialRun.advance (Zipper.step table) start i = some z ∧
          configurationAt qs ls rs (natSet i) (encodeZipper code z) := by
      induction i with
      | zero =>
        obtain ⟨q, l, r, aq, al, ar, eq⟩ := beginRun
        exact ⟨start, rfl, eq ▸ ⟨aq, al, ar⟩⟩
      | succ i ih =>
        obtain ⟨z, run, atStart⟩ := ih (by omega)
        obtain ⟨j, hj, q, l, r, q', l', r', aq, al, ar, aq', al', ar', edge⟩ :=
          transitions (natSet i) (mem_of_lt (show i < n by omega))
        have jEq : j = natSet (i + 1) := succ_eq hj
        subst j
        have eq := configurationAt_unique hq hl hr (mem_of_lt (show i < n + 1 by omega))
          (c := ⟨q, l, r⟩) ⟨aq, al, ar⟩ atStart
        rw [eq] at edge
        obtain ⟨w, step, target⟩ := (binaryStep_iff_zipper_step code table z _).mp edge
        refine ⟨w, ?_, target ▸ ⟨aq', al', ar'⟩⟩
        rw [PartialRun.advance_succ]
        simpa only [run, Option.bind_some] using step
    obtain ⟨z, run, atEnd⟩ := trace n (Nat.le_refl n)
    obtain ⟨q, l, r, aq, al, ar, halted⟩ := endRun
    have eq := configurationAt_unique hq hl hr (mem_of_lt (Nat.lt_succ_self n))
      (c := ⟨q, l, r⟩) ⟨aq, al, ar⟩ atEnd
    exact ⟨n, z, run, eq ▸ halted⟩
  · rintro ⟨n, z, run, halted⟩
    let config (i : Nat) := (OpenTuring.PartialRun.advance (Zipper.step table) start i).getD start
    let encoded (i : Fin (n + 1)) := encodeZipper code (config i)
    let qs := finiteGraph (n + 1) fun i => (encoded i).state
    let ls := finiteGraph (n + 1) fun i => (encoded i).left
    let rs := finiteGraph (n + 1) fun i => (encoded i).right
    have atIndex (i : Fin (n + 1)) : configurationAt qs ls rs (natSet i) (encoded i) :=
      ⟨at_finiteGraph _ i, at_finiteGraph _ i, at_finiteGraph _ i⟩
    have runAt (i : Nat) (hi : i ≤ n) : OpenTuring.PartialRun.advance (Zipper.step table) start i = some (config i) := by
      have split : OpenTuring.PartialRun.advance (Zipper.step table) start n =
          (OpenTuring.PartialRun.advance (Zipper.step table) start i).bind (fun x => OpenTuring.PartialRun.advance (Zipper.step table) x (n - i)) := by
        conv_lhs => rw [← Nat.add_sub_of_le hi]
        exact PartialRun.advance_append _ _ _ _
      cases h : OpenTuring.PartialRun.advance (Zipper.step table) start i with
      | none => simp [h, run] at split
      | some x => simp [config, h]
    refine ⟨natSet n, natSet (n + 1), natSet 0, qs, ls, rs, natObject_natSet n,
      succ_natSet n, empty_natSet, functionOn_finiteGraph _ _, functionOn_finiteGraph _ _,
      functionOn_finiteGraph _ _, ?_, ?_, ?_⟩
    · exact ⟨_, _, _, (atIndex ⟨0, by omega⟩).1, (atIndex ⟨0, by omega⟩).2.1,
        (atIndex ⟨0, by omega⟩).2.2, rfl⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := (mem_natSet_iff i n).mp hi
      have advance := runAt (j + 1) (by omega)
      have prior := runAt j (by omega)
      rw [PartialRun.advance_succ, prior] at advance
      have source := atIndex ⟨j, by omega⟩
      have target := atIndex ⟨j + 1, by omega⟩
      exact ⟨natSet (j + 1), succ_natSet j, _, _, _, _, _, _,
        source.1, source.2.1, source.2.2, target.1, target.2.1, target.2.2,
        (binaryStep_iff_zipper_step code table _ _).mpr ⟨config (j + 1), advance, rfl⟩⟩
    · have finish := atIndex ⟨n, by omega⟩
      have eq : config n = z := Option.some.inj ((runAt n (Nat.le_refl n)).symm.trans run)
      exact ⟨_, _, _, finish.1, finish.2.1, finish.2.2, by simpa only [encoded, eq] using halted⟩

end OpenTuring.SetTheory.Standard
