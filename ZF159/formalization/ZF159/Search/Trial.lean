module
public import ZF159.Search.Growth
public import ZF159.Search.Words
public import OpenTuring.Search.StackTrials

@[expose] public section
namespace ZF159.Model
open OpenTuring.Encoding.Pairing.Cursor
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticModel OpenTuring.Search.StackTrials
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Blocks.Eight
open OpenTuring.Calculus.GuardedHull
open OpenTuring.Arithmetic.NativePA OpenTuring.RegisterMachine.ModelTransfer
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := model
noncomputable section
open scoped Classical

def Avoids (k n p : V) : Prop :=
  ∃ w t d h, Shape k n w h ∧ ¬ stops ⟨w,t,p,d,h⟩

theorem avoids_defined : ℒₒᵣ-relation₃ (Avoids (V := V)) := by
  let : ℒₒᵣ-relation₄ (Shape (V := V)) := shape_defined
  unfold Avoids
  iterate 4 apply Language.Definable.exs
  apply Language.Definable.and
  · definability
  · apply Language.Definable.not
    apply Arithmetic.defined
    defined_frame

theorem initial_avoids (h : ¬ ArithRMHalts (PAM V) program (ArithRMState.ofNat (PAM V) initial)) :
    Avoids (2 : V) 0 0 := by
  refine ⟨0,0,0,2,.inl ⟨rfl,rfl,rfl⟩,?_⟩
  have eq : ArithRMState.ofNat (PAM V) initial = Arithmetic.state 18 (clean 0 0 0 0 0 (2:V)) := by
    unfold ArithRMState.ofNat initial Arithmetic.state
    congr 1
    funext r
    apply PAM.ext
    rw [raw_ofNatA]
    revert r
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    repeat' constructor
  rw [eq] at h
  exact h

/-- The effect on the number of entries beneath the two working slots. -/
private theorem shape_axiom (f : Frame V) (a k n : V)
    (head : Shape k (n+1) (cantor f.top f.stack) 0) :
    (Shape k (n+1+1+1) (f.axiomNext a).stack (f.axiomNext a).hypothesis ∧
      (f.axiomNext a).cursor = cantorRight (diagonalEnd (if f.hypothesis + cantorLeft (cantorRight f.cursor) = a
        then a else 0) + cantorRight (cantorRight f.cursor))) ∨
    (Shape k (n+1+1+1+1+1) (f.axiomNext a).stack (f.axiomNext a).hypothesis ∧
      (f.axiomNext a).cursor = cantorRight (cantorRight f.cursor)) := by
  let d := f.depth + cantorLeft f.cursor
  let h := f.hypothesis + cantorLeft (cantorRight f.cursor)
  have genShape := push (by simp : (0:V) < n+1) head (cQ f.depth f.hypothesis) 0
  have propShape := push (by simp : (0:V) < n+1+1) genShape (cAxA7 a d h f.depth) 0
  unfold Frame.axiomNext
  dsimp only
  split
  · exact .inl ⟨push (by simp : (0:V) < n+1+1) genShape (cAxA7 a d h f.depth)
      (distribution a d h), rfl⟩
  · have distShape := push (by simp : (0:V) < n+1+1+1) propShape (distribution a d h) 0
    exact .inr ⟨push (by simp : (0:V) < n+1+1+1+1) distShape (bundled a d h) 0,rfl⟩

theorem finish_axiom (f : Frame V) (a k n : V)
    (head : Shape k (n+1) (cantor f.top f.stack) 0) (still : ¬ stops (f.axiomNext a)) :
    (Avoids k (n+1+1+1) (f.axiomNext a).cursor ∧
      (f.axiomNext a).cursor = cantorRight (diagonalEnd (if f.hypothesis + cantorLeft (cantorRight f.cursor) = a
        then a else 0) + cantorRight (cantorRight f.cursor))) ∨
    (Avoids k (n+1+1+1+1+1) (f.axiomNext a).cursor ∧
      (f.axiomNext a).cursor = cantorRight (cantorRight f.cursor)) := by
  rcases shape_axiom f a k n head with ⟨hw,hp⟩ | ⟨hw,hp⟩
  · exact .inl ⟨⟨_,_,_,_,hw,still⟩,hp⟩
  · exact .inr ⟨⟨_,_,_,_,hw,still⟩,hp⟩

theorem two_succ {x : V} (h : 2 ≤ x) : ∃ a, x = a+1+1 := by
  obtain ⟨a,eq⟩ := le_iff_exists_add.mp h
  rw [add_comm, ← one_add_one_eq_two, ← add_assoc] at eq
  exact ⟨a,eq⟩

/-- A continuing command costs at least one inverse projection and removes
at most one stack entry. Axiom commands add at least three entries. -/
theorem advance {k n p : V} (hk : 2 ≤ k) (hn : 0 < n) (run : Avoids k n p) :
    ∃ m q, Avoids k m q ∧ diagonalEnd q ≤ p ∧ n ≤ m+1 ∧
      (p = 0 → n = m+1) ∧ (2 ≤ cantorLeft p → n+1+1+1 ≤ m) := by
  obtain ⟨w,t,d,h,sw,alive⟩ := run
  have nz := nonempty sw hk hn
  let j := cantorLeft p
  let s := cantorRight p
  let f : Frame V := ⟨w,t,s,d,h⟩
  have decode : cantor j s = p := cantor_encode_decode p
  have hAlive : ¬ Arithmetic.Stops program 35 (clean w t s j d h) := by
    intro toEnd
    apply alive
    have start := f.packed_tag (Arithmetic.execution program) j nz
    rw [decode] at start
    exact start toEnd
  obtain ⟨n,rfl⟩ := eq_succ_of_pos hn
  rcases zero_or_succ j with eq | ⟨j',succ⟩
  · rw [eq] at hAlive
    have run := skip w t s d h nz
    unfold skipWord at run
    rw [←eq, decode] at run
    refine ⟨n,s,⟨_,_,_,_,OpenTuring.Search.StackTrials.pop sw, fun h => alive (run h)⟩,diagonalEnd_right_le p,le_rfl,
      fun _ => rfl,fun no => ?_⟩
    change 2 ≤ j at no
    rw [eq] at no
    exact False.elim ((_root_.not_lt_of_ge no) (by simp))
  rcases zero_or_succ j' with rfl | ⟨a,rfl⟩
  · rw [zero_add] at succ
    rw [succ] at hAlive
    have next := f.detach_run (Arithmetic.execution program)
    have stay : ¬ stops f.detachNext := fun h => hAlive (next h)
    unfold Frame.detachNext at stay
    dsimp only [f, Frame.stack, Frame.top, Frame.cursor, Frame.depth, Frame.hypothesis] at stay
    have level : ∀ m : V, n ≤ m → (n+1 ≤ m+1) := fun _ hm => _root_.add_le_add hm le_rfl
    have nonzero : p ≠ 0 := by
      intro eq
      have left := le_cantor_left (V := V) j s
      rw [decode, eq, succ] at left
      exact (_root_.not_lt_of_ge left) (by simp)
    have lower : ¬ (2 : V) ≤ cantorLeft p := by
      rw [show cantorLeft p = 1 from succ]
      simp
    have cost := (diagonalEnd_right_le s).trans (cantorRight_le p)
    split at stay
    · refine ⟨n+1+1,_,⟨_,_,_,_, push (by simp) sw 0 _,stay⟩,cost,level _ (by simp), ?_, ?_⟩
      · exact fun e => (nonzero e).elim
      · exact fun no => (lower no).elim
    · refine ⟨n,_,⟨_,_,_,_, OpenTuring.Search.StackTrials.pop sw,stay⟩,cost,le_rfl,fun _ => rfl,fun no => (lower no).elim⟩
  · rw [succ] at hAlive
    have next := f.axiom_run (Arithmetic.execution program) a
    have stay : ¬ stops (f.axiomNext a) := fun h => hAlive (next h)
    have shape := push (by simp : (0:V) < n+1) sw t 0
    have cases := finish_axiom f a k (n+1) shape stay
    have cost := axiom_cursor_bound f a
    change diagonalEnd (f.axiomNext a).cursor ≤ cantor (a+1+1) s at cost
    rw [←succ,decode] at cost
    have nonzero : p ≠ 0 := by
      intro eq
      have left := le_cantor_left (V := V) j s
      rw [decode, eq, succ] at left
      exact (_root_.not_lt_of_ge left) (by simp)
    rcases cases with ⟨hit,_⟩ | ⟨miss,_⟩
    · exact ⟨_,_,hit,cost,by simp [add_assoc],fun e => (nonzero e).elim,fun _ => le_rfl⟩
    · exact ⟨_,_,miss,cost,by simp [add_assoc],fun e => (nonzero e).elim,fun _ => by simp [add_assoc]⟩

/-- A block of three copies of a tag at least three executes a double miss. -/
theorem triple {k n j p : V}
    (hk : 2 ≤ k) (hn : 0 < n) (run : Avoids k n
      (cantor (3+j) (cantor (3+j) (cantor (3+j) p)))) :
    Avoids k (n+1+1+1+1+1) p := by
  obtain ⟨w,t,d,h,shape,alive⟩ := run
  have nz := nonempty shape hk hn
  let tag := 3+j
  let a := 1+j
  have code : a+1+1 = tag := by
    dsimp [a, tag]
    rw [← two_add_one_eq_three, ← one_add_one_eq_two]
    ac_rfl
  let x := d + tag
  let y := h + tag
  have lt : a < tag := by
    rw [←code]
    exact (lt_add_of_pos_right a (by simp : (0:V) < 1)).trans
      (lt_add_of_pos_right _ (by simp : (0:V) < 1))
  have xd : x ≠ a := ne_of_gt (lt.trans_le (by simp [x]))
  have yh : y ≠ a := ne_of_gt (lt.trans_le (by simp [y]))
  have step := axiom_run w t p d h a tag tag nz
  have head := push hn shape t 0
  have gen := push (by simp : (0:V) < n+1) head (cQ d h) 0
  have row := push (by simp [add_assoc] : (0:V) < n+1+1) gen (cAxA7 a x y d) 0
  have dist := push (by simp [add_assoc] : (0:V) < n+1+1+1) row (distribution a x y) 0
  have final := push (by simp [add_assoc] : (0:V) < n+1+1+1+1) dist (bundled a x y) 0
  refine ⟨_,0,0,0,final,fun stop => alive ?_⟩
  simp only [axWord, code, Frame.axiomNext, cantorLeft_pair, cantorRight_pair,
    ite_eq_right (show ¬ (h+tag = a ∨ d+tag = a) from fun eq => eq.elim yh xd)] at step
  exact step stop

end
end ZF159.Model
