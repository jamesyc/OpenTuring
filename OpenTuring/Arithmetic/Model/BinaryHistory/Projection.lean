module

public import OpenTuring.Arithmetic.Model.BinaryHistory
public import OpenTuring.Arithmetic.Model.Curried
public import OpenTuring.Machine.Binary.Terminal.Projection

/-! Extract the last active configuration of an arithmetic halting history.
The least-number argument takes place in each PA model. Its index need not
be a standard external natural number. -/

@[expose] public section

namespace OpenTuring.Arithmetic.Model.BinaryHistory.Projection
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Machine.Binary.Terminal OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
variable {N : Nat} {machine : TM N}

section FirstHalt
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)

noncomputable def scannedCode (A : Type) [L_arith.Structure A] (z : A) : A :=
  cFstA A (cSndA A (cSndA A z))

include hPA

private theorem next_state {z z' : A} (hs : ArithStepA A machine z z')
    (active : cFstA A z ≠ zeroA A) :
    ∃ (q : Fin N) (b : Bool), cFstA A z = ofNatA A (q.val+1) ∧
      scannedCode A z = ofNatA A (if b then 1 else 0) ∧
      cFstA A z' = ofNatA A (stateToNat (machine.trans q b).next) := by
  rcases hs with h | ⟨q,b,hq,hb,hstep⟩
  · exact (active h.1).elim
  · refine ⟨q,b,hq,hb,?_⟩
    dsimp only at hstep
    cases hd : (machine.trans q b).dir <;> rw [hd] at hstep <;> rw [hstep, cFstA, pa_cUnpair_cPair hPA]

private theorem accepts_at_halt_arm {z z' : A} (hs : ArithStepA A machine z z')
    (active : cFstA A z ≠ zeroA A) (stopped : cFstA A z' = zeroA A) :
    ∃ q b, machine.partialTable q b = none ∧ cFstA A z = ofNatA A (q.val+1) ∧
      scannedCode A z = ofNatA A (if b then 1 else 0) := by
  obtain ⟨q,b,hq,hb,hn⟩ := next_state hPA hs active
  have undef : (machine.trans q b).next = none := by
    cases he : (machine.trans q b).next with
    | none => rfl
    | some w =>
      rw [he] at hn
      exact ((basicLaws_of_model hPA).succ_ne_zero _ (hn.symm.trans stopped)).elim
  exact ⟨q, b, by simp [TM.partialTable, Transition.toAction, undef], hq, hb⟩

/-- Stop immediately before the first transition to the terminal state.
The row and bit are recovered from the model, even for a table with multiple exits. -/
theorem exists_pre_halt_of_sigma1 [NeZero N] (h : A ⊨ sigma1Halts machine) :
    ∃ a b stop : A,
      betaA A a b (zeroA A) = initZConfigA A ∧
      (∀ i : A, ltA A i stop → ArithStepA A machine (betaA A a b i) (betaA A a b (succA A i))) ∧
      (∀ i : A, leA A i stop → cFstA A (betaA A a b i) ≠ zeroA A) ∧
      ∃ q bit, machine.partialTable q bit = none ∧
        cFstA A (betaA A a b stop) = ofNatA A (q.val+1) ∧
        scannedCode A (betaA A a b stop) = ofNatA A (if bit then 1 else 0) := by
  obtain ⟨k,a,b,z,⟨hi,hedges,hk⟩,hz⟩ := (realize_sigma1Halts hPA machine).mp h
  let P := fun i => cFstA A (betaA A a b i) = zeroA A
  have hβ : DefinableFun1 A (fun i => betaA A a b i) :=
    DefinableFun1.app2 (g := modA A) (pa_definableFun2_mod hPA) (DefinableFun1.const a)
      (DefinableFun1.comp DefinableFun1.succ
        (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.succ (DefinableFun1.const b)))
  have hP : Definable1 A P := Definable1.eq_const_right
    (DefinableFun1.comp (pa_definableFun1_cFst hPA) hβ)
  have hPk : P k := by simpa [P,hk] using hz
  obtain ⟨first,hfirst,minimal⟩ := pa_least_number hPA hP ⟨k,hPk⟩
  have nzero : ¬ P (zeroA A) := by
    change cFstA A (betaA A a b (zeroA A)) ≠ zeroA A
    rw [hi,initZConfigA,cFstA,pa_cUnpair_cPair hPA]
    exact (basicLaws_of_model hPA).succ_ne_zero _
  rcases pa_cases hPA first with rfl | ⟨stop,rfl⟩
  · exact (nzero hfirst).elim
  · have active (i : A) (hi : leA A i stop) : ¬ P i :=
      minimal i ((pa_lt_succ_iff_le hPA).mpr hi)
    have hsl : ltA A stop (succA A stop) := (pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA _)
    have hsk : ltA A stop k := by
      rcases pa_lt_trichotomy hPA k (succA A stop) with hlt | he | hlt
      · exact (minimal _ hlt hPk).elim
      · simpa only [he] using hsl
      · exact pa_lt_trans hPA hsl hlt
    refine ⟨a,b,stop,hi,fun i hlt => hedges i (pa_lt_trans hPA hlt hsk),active,?_⟩
    exact accepts_at_halt_arm hPA (hedges stop hsk) (active _ (pa_le_refl hPA _)) hfirst

end FirstHalt



variable (A : Type) [L_arith.Structure A]

noncomputable def projectedState (z : A) : A := subA A (cFstA A z) (ofNatA A 1)
noncomputable def projectedLeft (z : A) : A := cFstA A (cSndA A z)
noncomputable def shiftedRight (z : A) : A := cSndA A (cSndA A (cSndA A z))
noncomputable def bitStack (x v : A) : A := addA A x (mulA A (ofNatA A 2) v)
noncomputable def projectedRight (z : A) : A := bitStack A (scannedCode A z) (shiftedRight A z)

def StackCons (b : Bool) (tail word : A) : Prop :=
  word = bitStack A (ofNatA A (if b then 1 else 0)) tail

def NumericStep (machine : TM N) (q l r q' l' r' : A) : Prop :=
  ∃ (i : Fin N) (b : Bool) (a : OpenTuring.Machine.Binary.Action (Fin N)), machine.partialTable i b = some a ∧
    q = ofNatA A i.val ∧ q' = ofNatA A a.next.val ∧ ∃ t, StackCons A b t r ∧
      match a.direction with
      | .right => StackCons A a.write l l' ∧ r' = t
      | .left => ∃ bit : Bool, ∃ m, StackCons A bit l' l ∧ StackCons A a.write t m ∧
          StackCons A bit m r'

variable {A} (hPA : A ⊨ PA)
include hPA

private theorem unoffset {q : Nat} {x : A} (hx : x = ofNatA A (q+1)) :
    subA A x (ofNatA A 1) = ofNatA A q := by
  apply pa_sub_eq_of_add_eq hPA
  rw [pa_ofNat_add hPA, hx, Nat.add_comm]

private theorem div_split (x : A) : ∃ b : Bool,
    modA A x (ofNatA A 2) = ofNatA A (if b then 1 else 0) ∧
    StackCons A b (divA A x (ofNatA A 2)) x := by
  have htwo : ofNatA A 2 ≠ zeroA A := (basicLaws_of_model hPA).succ_ne_zero _
  obtain ⟨n,hn,hv⟩ := pa_lt_ofNat_cases hPA (pa_mod_lt hPA x _ htwo)
  have eqn := pa_div_add_mod hPA x _ htwo
  rw [pa_add_comm hPA, hv] at eqn
  rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
  · exact ⟨false,hv,eqn⟩
  · exact ⟨true,hv,eqn⟩

private theorem fstPair (x y : A) : cFstA A (cPairA A x y) = x := by
  rw [cFstA,pa_cUnpair_cPair hPA]
private theorem sndPair (x y : A) : cSndA A (cPairA A x y) = y := by
  rw [cSndA,pa_cUnpair_cPair hPA]

theorem projected_transition {z z' : A} (h : ArithStepA A machine z z')
    (active : cFstA A z ≠ zeroA A) (continues : cFstA A z' ≠ zeroA A) :
    NumericStep A machine (projectedState A z) (projectedLeft A z) (projectedRight A z)
      (projectedState A z') (projectedLeft A z') (projectedRight A z') := by
  rcases h with h | ⟨q,b,hq,hb,hs⟩
  · exact (active h.1).elim
  · dsimp only at hs
    generalize htr : machine.trans q b = tr at hs
    rcases tr with ⟨w,d,nq⟩
    cases nq with
    | none =>
      cases d <;> simp only at hs <;> rw [hs, fstPair hPA] at continues <;> exact (continues rfl).elim
    | some next =>
      let a : OpenTuring.Machine.Binary.Action (Fin N) := ⟨w,d,next⟩
      have ht : machine.partialTable q b = some a := by rw [TM.partialTable,htr]; rfl
      refine ⟨q,b,a,ht,unoffset hPA hq,?_,shiftedRight A z,?_,?_⟩
      · cases d <;> simp only at hs <;> rw [hs,projectedState,fstPair hPA] <;> exact unoffset hPA rfl
      · change bitStack A (scannedCode A z) _ = bitStack A _ _
        rw [show scannedCode A z = _ from hb]
      · cases d with
        | left =>
          rw [hs]
          simp only [a,projectedLeft,projectedRight,scannedCode,shiftedRight,
            sndPair hPA,fstPair hPA]
          obtain ⟨bit,hbit,hleft⟩ := div_split hPA (projectedLeft A z)
          exact ⟨bit,_,hleft,rfl,congrArg (fun x => bitStack A x _) hbit⟩
        | right =>
          rw [hs]
          simp only [a,projectedLeft,projectedRight,scannedCode,shiftedRight,
            sndPair hPA,fstPair hPA]
          refine ⟨rfl,?_⟩
          let x := shiftedRight A z
          have hsplit := pa_div_add_mod hPA x (ofNatA A 2) ((basicLaws_of_model hPA).succ_ne_zero _)
          rw [pa_add_comm hPA] at hsplit
          exact hsplit.symm

/-- β, Cantor projections, state reindexing, and the inclusive right stack
preserve first-order definability with parameters in every PA model. -/
theorem projected_definable (a b : A) :
    DefinableFun1 A (fun i => projectedState A (betaA A a b i)) ∧
    DefinableFun1 A (fun i => projectedLeft A (betaA A a b i)) ∧
    DefinableFun1 A (fun i => projectedRight A (betaA A a b i)) := by
  have hβ : DefinableFun1 A (fun i => betaA A a b i) :=
    DefinableFun1.app2 (g := modA A) (pa_definableFun2_mod hPA) (DefinableFun1.const a)
      (DefinableFun1.comp DefinableFun1.succ
        (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.succ (DefinableFun1.const b)))
  have hs := DefinableFun1.comp (pa_definableFun1_cSnd hPA) hβ
  have hss := DefinableFun1.comp (pa_definableFun1_cSnd hPA) hs
  unfold projectedState projectedLeft projectedRight shiftedRight bitStack scannedCode
  exact ⟨DefinableFun1.app2 (pa_definableFun2_sub hPA)
      (DefinableFun1.comp (pa_definableFun1_cFst hPA) hβ) (DefinableFun1.const _),
    DefinableFun1.comp (pa_definableFun1_cFst hPA) hs,
    DefinableFun1.app2 DefinableFun2.add (DefinableFun1.comp (pa_definableFun1_cFst hPA) hss)
      (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const _) (DefinableFun1.comp
        (pa_definableFun1_cSnd hPA) hss))⟩

/-- An arbitrary PA model that satisfies the packed halting sentence has
a definable trace in the coordinates used by the membership-language formula. -/
theorem numeric_run_of_sigma1 [NeZero N] (h : A ⊨ sigma1Halts machine) :
    ∃ (k : A) (q l r : A → A),
      DefinableFun1 A q ∧ DefinableFun1 A l ∧ DefinableFun1 A r ∧
      q (zeroA A) = zeroA A ∧ l (zeroA A) = zeroA A ∧ r (zeroA A) = zeroA A ∧
      (∀ i : A, ltA A i k → NumericStep A machine (q i) (l i) (r i)
        (q (succA A i)) (l (succA A i)) (r (succA A i))) ∧
      ∃ i bit t, machine.partialTable i bit = none ∧ q k = ofNatA A i.val ∧ StackCons A bit t (r k) := by
  obtain ⟨a,b,k,hi,hs,act,j,bit,missing,hq,hb⟩ := exists_pre_halt_of_sigma1 hPA h
  obtain ⟨dq,dl,dr⟩ := projected_definable hPA a b
  refine ⟨k,_,_,_,dq,dl,dr,?_,?_,?_,?_,j,bit,shiftedRight A (betaA A a b k),missing,?_,?_⟩
  · rw [hi,projectedState,initZConfigA,fstPair hPA]
    exact unoffset (q := 0) hPA rfl
  · rw [hi,projectedLeft,initZConfigA,sndPair hPA,fstPair hPA]
  · simp only [hi,projectedRight,bitStack,scannedCode,shiftedRight,initZConfigA,
      sndPair hPA,fstPair hPA,(basicLaws_of_model hPA).mul_zero,(basicLaws_of_model hPA).add_zero]
  · intro i hlt
    have hi' := ((pa_lt_iff_le_and_ne hPA).mp hlt).1
    have hsi : leA A (succA A i) k := by
      obtain ⟨d,hd⟩ := hlt
      exact ⟨d, by rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, hd]⟩
    exact projected_transition hPA (hs i hlt) (act i hi') (act _ hsi)
  · exact unoffset (q := j.val) hPA hq
  · exact congrArg (fun x => bitStack A x _) hb

end OpenTuring.Arithmetic.Model.BinaryHistory.Projection
