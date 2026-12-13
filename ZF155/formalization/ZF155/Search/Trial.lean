module
public import ZF155.Execution.Guards
public import OpenTuring.Calculus.GuardedHull.Standard

@[expose] public section
open OpenTuring.Calculus.GuardedHull.Native
namespace ZF155
open OpenTuring.Encoding.Pairing.Cantor OpenTuring.Calculus.CGB2

abbrev tail (p : Nat) := (unpair p).2
abbrev dropFour (p : Nat) := tail (tail (tail (tail p)))

/-- At dispatch, k is the next trial counter and n includes its stack slot.
At depth zero the counter has already been popped into H. -/
def Ready (I : Interpretation) (k n w t h : Nat) :=
  (n = 0 ∧ w = 0 ∧ h = k) ∨ (Stack I k n w ∧ Valid I t ∧ Valid I h)

def Returns (I : Interpretation) (k : Nat) (post : Nat → Nat → Prop) (i : Nat) (s : File) :=
  ∃ n w t p d h, Walk i s 20 (clean w t p 0 d h) ∧ Ready I k n w t h ∧ post n p

variable {I : Interpretation}
variable {k n : Nat} {post : Nat → Nat → Prop}

theorem Walk.returns {i j : Nat} {s u : File} (first : Walk i s j u)
    (rest : Returns I k post j u) : Returns I k post i s := by
  obtain ⟨n,w,t,p,d,h,run,ok⟩ := rest
  exact ⟨_,_,_,_,_,_,first.trans run,ok⟩

theorem pop (w t p d : Nat) (sw : Stack I k (n+1) w) (vt : Valid I t) (ok : post n p) :
    Returns I k post 10 (clean w t p 0 d 0) := by
  have first := unpair_block (i := 10) (r := 0) (by decide +kernel)
    (fun x y z => ⟨x,z,t,p,0,d,0,y⟩) (by constructor <;> intros <;> rfl) w
  have last := move_block (i := 18) (r := 7) (s := 6) (by decide +kernel)
    (fun x y => ⟨(unpair w).2,0,t,p,0,d,y,x⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (unpair w).1 0
  rw [Nat.zero_add] at last
  refine ⟨n,_,_,_,_,_, first.trans last, ?_,ok⟩
  cases sw with
  | base => simp only [unpair_pair]; exact .inl ⟨rfl,rfl,rfl⟩
  | push vx rest => simp only [unpair_pair]; exact .inr ⟨rest,vt,vx⟩

theorem shift (w t p d h : Nat) (sw : Stack I k (n+1) w) (vt : Valid I t) (vh : Valid I h) (ok : post n p) :
    Returns I k post 2305 (clean w t p 0 d h) := by
  have left := move_block (i := 2305) (r := 2) (s := 7) (by decide +kernel)
    (fun x y => ⟨w,0,x,p,0,d,h,y⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) t 0
  rw [Nat.zero_add] at left
  have copy (x y z : Nat) : Walk 2307 ⟨w,0,y,p,0,d,x,z⟩ 2310 ⟨w,0,y+x,p,0,d,0,z+x⟩ := by
    have k : decAt 2307 6 2308 2310 := by decide +kernel
    have l : incAt 2308 2 2309 := by decide +kernel
    have m : incAt 2309 7 2307 := by decide +kernel
    induction x generalizing y z with
    | zero => exact Walk.zero k _ rfl
    | succ x ih =>
      rw [show y+x.succ = y+1+x by omega, show z+x.succ = z+1+x by omega]
      exact (Walk.dec k _ x rfl).trans ((Walk.inc l _).trans ((Walk.inc m _).trans (ih _ _)))
  have mid := copy h 0 t
  have right := move_block (i := 2310) (r := 7) (s := 6) (by decide +kernel)
    (fun x y => ⟨w,0,h,p,0,d,y,x⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (t+h) 0
  rw [Nat.zero_add] at mid right
  have inc : incAt 2312 7 0 := by decide +kernel
  have test := compare_block (i := 0) (dead := 9) (diff := 10) (by decide +kernel) w h p 0 d (t+h) 1
  have safe : t+h ≠ 1 := by have := vt.ne_one; have := vh.ne_one; omega
  rw [ite_eq_right safe] at test
  exact (left.trans (mid.trans (right.trans ((Walk.inc inc _).trans test)))).returns
    (pop _ _ _ _ sw vh ok)

theorem apply_rule (w t p d h : Nat) (sw : Stack I k (n+1) w)
    (mp : ∀ x, h = cI t x → Valid I x) (ok : post n (tail p)) : Returns I k post 2249 (clean w t p 0 d h) := by
  let u := d+(unpair p).1
  let q := (unpair p).2
  have read := read_block (i := 2249) (r := 5) (by decide +kernel)
    (fun x y z v => ⟨w,z,t,x,0,v,h,y⟩)
    (by intro; constructor <;> intros <;> rfl) (by intros; rfl) (by intros; rfl) p d
  have push := push_block (i := 2259) (by decide +kernel) w t q 0 u h
  have copy := copy_block (i := 2267) (r := 5) (by decide +kernel)
    (fun x y z => ⟨pair t w,0,y,q,0,x,h,z⟩) (by constructor <;> intros <;> rfl) u 0
  rw [Nat.zero_add] at copy
  have imp := imp_block (i := 2272) (by decide +kernel) (pair t w) u q 0 u h
  simp only [unpair_pair] at imp
  have move := move_block (i := 2291) (r := 2) (s := 7) (by decide +kernel)
    (fun x y => ⟨w,0,x,q,0,u,h,y⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (cI t u) 0
  rw [Nat.zero_add] at move
  have test := compare_block (i := 2293) (dead := 2304) (diff := 2305) (by decide +kernel)
    w 0 q 0 u h (cI t u)
  refine (read.trans (push.trans (copy.trans (imp.trans (move.trans test))))).returns ?_
  split
  · rename_i eq
    have extract (x y : Nat) : Walk 2301 (clean w 0 q 0 x y) 2305 (clean w 0 q 0 0 (y+x)) := by
      have k : decAt 2301 5 2303 2305 := by decide +kernel
      have l : incAt 2303 6 2301 := by decide +kernel
      induction x generalizing y with
      | zero => exact Walk.zero k _ rfl
      | succ x ih =>
        rw [show y+x.succ = y+1+x by omega]
        exact (Walk.dec k _ x rfl).trans ((Walk.inc l _).trans (ih _))
    have endRun := extract u 0
    rw [Nat.zero_add] at endRun
    exact endRun.returns (shift _ _ _ _ _ sw .zero (mp u eq) ok)
  · exact shift _ _ _ _ _ sw .zero .zero ok

/-- The AX branch pushes the old top and a generalization of its hypothesis,
then emits the guarded schemas and deliberately fails the following MP test. -/
theorem axioms (w t p a d h : Nat) (sw : Stack I k (n+1) (pair t w)) (vh : Valid I h)
    (ok : ∀ m, post (m+n+2) (tail (tail (tail p)))) :
    Returns I k post 43 (clean w t p a d h) := by
  let b := d+(unpair p).1
  let c := h+(unpair (unpair p).2).1
  let q := (unpair (unpair p).2).2
  let y := pair (cQ d h) (pair t w)
  let z := pair (cAxA7 a b c d) y
  have sz : Stack I k (n+1+2) z := .push (.a7 a b c d) (.push (vh.gen d) sw)
  obtain ⟨out,x,m,last,good⟩ := both_guards z q a b c sz
  have run := Emitter.emit (OpenTuring.RegisterMachine.Blocks.Eight.Native.execution program) w t p a d h
  simp only [native_run, OpenTuring.Internal.cantorLeft, OpenTuring.Internal.cantorRight,
    OpenTuring.Internal.cantorDecode_nat, OpenTuring.Internal.cantor_nat,
    OpenTuring.Calculus.GuardedHull.native_cQ, OpenTuring.Calculus.GuardedHull.native_cAxA7,
    OpenTuring.Calculus.GuardedHull.native_distribution, OpenTuring.Calculus.GuardedHull.native_congruence,
    OpenTuring.Calculus.GuardedHull.native_vacuity, OpenTuring.Calculus.GuardedHull.native_gate] at run
  refine run.returns ?_
  rw [show m+(n+1+2) = m+n+2+1 by omega] at good
  exact last.returns (apply_rule out x q a 0 good (by intro u eq; unfold cI at eq; omega) (ok m))

end ZF155
