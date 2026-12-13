module
public import I0_387.Arithmetic.Unary

@[expose] public section
namespace I0_387Native.Physical
open OpenTuring.Machine.Offset OpenTuring.Arithmetic.Machine.Offset I0_387.Physical OpenTuring.RegisterMachine.Observable Unary
open I0_387.Unary (Goes incChain decChain inc_rows dec_rows)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def rightWord (gap : V) (vs : List V) := ones gap (z (z (file vs 0)))

noncomputable def fullFrame (a : Nat) (gap l : V) (vs : List V) : V :=
  modelWindow (boundary a) l (rightWord gap vs)

def PositiveRun (c d : V) := ∃ n : V, 0 < n ∧ trace I0_387.offsetMachine n c = d
def Stops (c : V) := ∃ n : V, Terminal I0_387.offsetMachine (trace I0_387.offsetMachine n c)

inductive ActionSound (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a : Nat) : Dispatch → Prop
  | pure {b} (exec : ∀ (gap l : V) (vs : List V), PositiveRun (fullFrame a gap l vs) (fullFrame b gap l vs)) :
      ActionSound V a (.pure b)
  | halt (exec : ∀ (gap l : V) (vs : List V), Stops (fullFrame a gap l vs)) :
      ActionSound (V := V) a (.observe .halt)
  | inc {b} (i : Nat) (hi : i < 9) (exec : ∀ gap l (pre post : List V) v, pre.length = i →
      PositiveRun (fullFrame a gap l (pre ++ v :: post))
        (fullFrame b (gap+1) l (pre ++ (v+1) :: post))) :
      ActionSound (V := V) a (.observe (.inc (logicalSlot.getD i 9) b))
  | dec {b c} (i : Nat) (hi : i < 9) (pos : ∀ gap l (pre post : List V) v, pre.length = i →
      PositiveRun (fullFrame a gap l (pre ++ (v+1) :: post))
        (fullFrame b (gap+1) l (pre ++ v :: post)))
      (zero : ∀ gap l (pre post : List V), pre.length = i →
        PositiveRun (fullFrame a gap l (pre ++ 0 :: post))
          (fullFrame c gap l (pre ++ 0 :: post))) :
      ActionSound (V := V) a (.observe (.dec (logicalSlot.getD i 9) c b))

private theorem padded {q reader : Nat} (outward : Goes q true true true q)
    (inward : Goes reader true true false reader) (gap fin fout p : V)
    (core : ∀ t, Runs (away q fin (o t)) (back reader fout (o t))) :
    Runs (away q (ones gap fin) (o p)) (away reader (o (ones gap fout)) p) := by
  have first := scan_away outward gap fin (o p)
  have last := scan_back inward gap fout (o p)
  simp only [ones_slide,ones_succ] at first last
  rw [back_push reader true (ones gap fout) p] at last
  exact first.trans ((core (ones gap p)).trans last)

private theorem reader147 : Goes 147 true true false 147 := by unfold Goes; decide +kernel
private theorem reader109 : Goes 109 true true false 109 := by unfold Goes; decide +kernel

private theorem gate_run {a q reader b : Nat} {gap gap' l : V} {cells : List Bool} {vs vs' : List V}
    (dispatchRun : depart (boundary a) = some ⟨q, true :: cells, []⟩)
    (ret : returnAddress reader ⟨q,true :: cells,[]⟩ = some b)
    (middle : ∀ p, Runs (away q (rightWord gap vs) (o p))
      (away reader (o (rightWord gap' vs')) p)) :
    PositiveRun (fullFrame a gap l vs) (fullFrame b gap' l vs') := by
  obtain ⟨n,hn,first⟩ := I0_387Native.depart_model dispatchRun l (rightWord gap vs)
  obtain ⟨m,mid⟩ := middle (cells.foldr modelPush l)
  have ret' : (walk 200 ⟨reader,cells,[true]⟩).bind address = some b := ret
  obtain ⟨w,runWindow,exactAddress⟩ := Option.bind_eq_some_iff.mp ret'
  obtain ⟨j,finish⟩ := I0_387Native.walk_model runWindow l (rightWord gap' vs')
  rw [address_exact exactAddress] at finish
  refine ⟨n+m+j,lt_of_lt_of_le hn (by simp),?_⟩
  unfold fullFrame
  rw [trace_add,trace_add,first]
  change trace I0_387.offsetMachine j (trace I0_387.offsetMachine m
    (away q (rightWord gap vs) (o (cells.foldr modelPush l)))) = _
  rw [mid]
  exact finish

private theorem gate_inc {a b i : Nat} {cells : List Bool} (hi : i < 9)
    (departure : depart (boundary a) = some ⟨incChain.getD (i+2) 0, true :: cells, []⟩)
    (ret : returnAddress 147 ⟨incChain.getD (i+2) 0,true :: cells,[]⟩ = some b) :
    ActionSound (V := V) a (.observe (.inc (logicalSlot.getD i 9) b)) := by
  refine .inc i hi ?_
  intro gap l pre post v hi'
  subst i
  apply gate_run departure ret
  intro p
  have traverse := padded (inc_rows ⟨pre.length+1,by omega⟩).2 reader147 gap _ _ p
    (increment pre post (by omega) v)
  simpa [rightWord, ones_slide] using traverse

private theorem gate_dec {a b c i : Nat} {cells : List Bool} (hi : i < 9)
    (departure : depart (boundary a) = some ⟨decChain.getD (i+2) 0, true :: cells, []⟩)
    (pos : returnAddress 147 ⟨decChain.getD (i+2) 0,true :: cells,[]⟩ = some b)
    (zero : returnAddress 109 ⟨decChain.getD (i+2) 0,true :: cells,[]⟩ = some c) :
    ActionSound (V := V) a (.observe (.dec (logicalSlot.getD i 9) c b)) := by
  refine .dec i hi ?_ ?_
  · intro gap l pre post v hi'
    subst i
    apply gate_run departure pos
    intro p
    have traverse := padded (dec_rows ⟨pre.length+1,by omega⟩).2 reader147 gap _ _ p
      (decrementPositive pre post (by omega) v)
    simpa [rightWord, ones_slide] using traverse
  · intro gap l pre post hi'
    subst i
    apply gate_run departure zero
    intro p
    exact padded (dec_rows ⟨pre.length+1,by omega⟩).2 reader109 gap _ _ p
      (fun t => decrementZero pre post (by omega) (o t))


/-- All branches of one successfully reconstructed instruction are valid
for arbitrary input registers, arbitrary padding, and the entire left tail. -/
theorem dispatch_sound {a : Nat} {d : Dispatch} (h : dispatch a = some d) : ActionSound (V := V) a d := by
  by_cases invalid : ¬ a < 2305843009213693952
  · simp [dispatch, failure, guard, invalid] at h
  have valid : a < 2305843009213693952 := Classical.byContradiction invalid
  cases e : depart (boundary a) with
  | none => simp [dispatch,failure,guard,valid,e] at h
  | some w =>
    rcases w with ⟨q,ls,rs⟩
    by_cases halted : q = 387
    · subst q
      simp [dispatch,failure,guard,valid,e] at h
      subst d
      apply ActionSound.halt
      intro gap l vs
      obtain ⟨n,_,t⟩ := I0_387Native.depart_model e l (rightWord gap vs)
      refine ⟨n,?_⟩
      rw [fullFrame,t]
      exact terminal_387 _ _
    by_cases home : q = 202
    · subst q
      cases eq : address ⟨202,ls,rs⟩ with
      | none => simp [dispatch,failure,guard,valid,e,eq] at h
      | some next =>
        simp [dispatch,failure,guard,valid,e,eq] at h
        subst d
        apply ActionSound.pure
        intro gap l vs
        rw [address_exact eq] at e
        exact I0_387Native.depart_model e l (rightWord gap vs)
    by_cases outside : ¬ ((rs = [] ∧ ls.length = 75) ∧ ls.head? = some true)
    · simp [dispatch,failure,guard,valid,e,home,halted,outside] at h
    have inside := Classical.byContradiction outside
    have empty : rs = [] := inside.1.1
    have head : ls.head? = some true := inside.2
    subst rs
    cases ls with
    | nil => contradiction
    | cons bit cells =>
      simp at head
      subst bit
      cases pos : returnAddress 147 ⟨q,true :: cells,[]⟩ with
      | none => simp [dispatch,failure,guard,valid,e,home,halted,inside,pos] at h
      | some b =>
        cases idx : incAtGate.idxOf? q with
        | some i =>
          obtain ⟨hi, hq, _⟩ := List.idxOf?_eq_some_iff.mp idx
          have bound : i < 9 := hi
          have logical : i < logicalSlot.length := bound
          have source : incAtGate[i] = incChain.getD (i+2) 0 := congrFun (funext
            (show ∀ j : Fin 9, incAtGate[j.val] = incChain.getD (j.val+2) 0 by decide +kernel)) ⟨i,bound⟩
          have idslot : logicalSlot.getD i 9 = logicalSlot[i] := by simp [List.getD,logical]
          have hv : d = .observe (.inc (logicalSlot.getD i 9) b) := by
            simpa [dispatch,failure,guard,valid,e,home,halted,inside,pos,idx,idslot,logical] using h.symm
          subst d
          rw [hq.symm.trans source] at e
          apply gate_inc bound e
          simpa [hq.symm.trans source] using pos
        | none =>
          cases idxD : decAtGate.idxOf? q with
          | none => simp [dispatch,failure,guard,valid,e,home,halted,inside,pos,idx,idxD] at h
          | some i =>
            obtain ⟨hi,hq,_⟩ := List.idxOf?_eq_some_iff.mp idxD
            have bound : i < 9 := hi
            have logical : i < logicalSlot.length := bound
            have source : decAtGate[i] = decChain.getD (i+2) 0 := congrFun (funext
              (show ∀ j : Fin 9, decAtGate[j.val] = decChain.getD (j.val+2) 0 by decide +kernel)) ⟨i,bound⟩
            have idslot : logicalSlot.getD i 9 = logicalSlot[i] := by simp [List.getD,logical]
            cases neg : returnAddress 109 ⟨q,true :: cells,[]⟩ with
            | none => simp [dispatch,failure,guard,valid,e,home,halted,inside,pos,idx,idxD,neg] at h
            | some c =>
              have hv : d = .observe (.dec (logicalSlot.getD i 9) c b) := by
                simpa [dispatch,failure,guard,valid,e,home,halted,inside,pos,idx,idxD,neg,idslot,logical] using h.symm
              subst d
              rw [hq.symm.trans source] at e
              apply gate_dec bound e
              · simpa [hq.symm.trans source] using pos
              · simpa [hq.symm.trans source] using neg

end I0_387Native.Physical
