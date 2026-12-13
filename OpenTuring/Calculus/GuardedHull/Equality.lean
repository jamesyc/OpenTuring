module
public import OpenTuring.Calculus.GuardedHull.Binding

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.World
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop} {R : Rules P}
noncomputable section
variable {w v : World R} {i j k x y z a b c d : V}

variable {t : V}

theorem comparison_fixed (ix : i ≠ x) (iy : i ≠ y)
    (dx : d ≠ x) (dy : d ≠ y) (di : d ≠ i) (dj : d ≠ j) (dk : d ≠ k) :
    Fixed R j k d (comparison x y i) := by
  intro w v m s wd
  have vd := (s.keep wd m dj dk).1
  rw [comparison_iff ix.symm iy.symm,comparison_iff ix.symm iy.symm]
  unfold Agree
  rw [s.fixed wd vd dx di,s.fixed wd vd dy di,s.fixed wd vd di dx,s.fixed wd vd di dy]

theorem comparison_variant (ix : i ≠ x) (iy : i ≠ y) (dx : d ≠ x) (dy : d ≠ y) :
    Variant R j k i d (comparison x y i) (comparison x y d) := by
  intro w m e
  have ex := e.test m ix.symm dx.symm
  have ey := e.test m iy.symm dy.symm
  rw [comparison_iff ix.symm iy.symm,comparison_iff dx.symm dy.symm]
  unfold Agree
  rw [ex.1,ex.2,ey.1,ey.2]

theorem test_fixed (gi : Good R i)
    (ix : i ≠ x) (iy : i ≠ y) (ij : i ≠ j) (ik : i ≠ k)
    (ax : a ≠ x) (ay : a ≠ y) (aj : a ≠ j) (ak : a ≠ k) :
    Fixed R j k a (cQ i (comparison x y i)) := by
  refine fixed_all gi ij ik aj ak (cI x y) ?_
  intro d lt dj dk di da
  have dx := (lt_trans (left_lt x y) lt).ne'
  have dy := (lt_trans (right_lt x y) lt).ne'
  exact ⟨comparison x y d,comparison_fixed ix iy dx dy di dj dk,
    comparison_variant ix iy dx dy,comparison_fixed dx dy ix iy di.symm ij ik,
    comparison_fixed dx dy ax ay da.symm aj ak⟩

/-- Turn the reserved test in translated equality into the two incidence
tests at an arbitrary good binder. No primitive equality is assumed. -/
theorem change_test (e : w.holds (cQ i (comparison x y i))) (m : w.Inc j k)
    (gi : Good R i) (ix : i ≠ x) (iy : i ≠ y) (ij : i ≠ j) (ik : i ≠ k)
    (ga : Good R a) (ax : a ≠ x) (ay : a ≠ y) (aj : a ≠ j) (ak : a ≠ k) :
    w.holds (cQ a (comparison x y a)) := by
  by_cases ai : a = i
  · rwa [ai]
  refine box.mpr fun v s => (comparison_iff ax.symm ay.symm).mpr ?_
  have mv := (s.keep (ga w) m aj ak).2
  have ev := (test_fixed gi ix iy ij ik ax ay aj ak m s (ga w)).mp e
  obtain ⟨u,r,eu⟩ := mv.copy a i
  have mu := (r.keep (gi v) mv ij ik).2
  have cmp := (comparison_iff ix.symm iy.symm).mp (r ev)
  exact (cmp.via eu (ga u) mu aj ak ax ay ix iy).move r.symm gi ix iy (Ne.symm ai)

open scoped Classical
def inequality (i x y : V) := notCode (cQ i (comparison x y i))

/-- CGB2 uses the opposite incidence convention. Self-membership
is false irrespective of the value of the raw atom. -/
def nonmember (x y : V) := if x = y then (0 : V) else cM y x

@[simp] theorem nonmember_iff : w.holds (nonmember x y) ↔ ¬ w.Inc y x := by
  by_cases eq : x = y
  · simp [nonmember,eq,Inc,w.thm R.zero]
  simp [nonmember,eq,Inc,Ne.symm eq]

theorem equality_witness (m : w.Inc j k)
    (gx : Good R x) (xj : x ≠ j) (xk : x ≠ k)
    (gy : Good R y) (yj : y ≠ j) (yk : y ≠ k)
    (gi : Good R i) (ix : i ≠ x) (iy : i ≠ y) (ij : i ≠ j) (ik : i ≠ k) :
    ¬ w.holds (cQ y (inequality i x y)) := by
  obtain ⟨v,s,e⟩ := m.copy x y
  exact fun h => neg.mp (s h) (e.boxed gx (s.keep (gy w) m yj yk).2 xj xk gi ix iy ij ik)

theorem congruence_tests (m : w.Inc j k)
    (gi : Good R i) (ix : i ≠ x) (iy : i ≠ y) (ij : i ≠ j) (ik : i ≠ k)
    (ga : Good R a) (ax : a ≠ x) (ay : a ≠ y) (aj : a ≠ j) (ak : a ≠ k)
    (e : ¬ w.holds (inequality i x y)) :
    w.holds (cQ a (cI (nonmember a y) (nonmember a x))) ∧
    w.holds (cQ a (cI (nonmember y a) (nonmember x a))) := by
  have both := change_test (not_not.mp (mt neg.mpr e)) m gi ix iy ij ik ga ax ay aj ak
  have h (v : World R) (s : w.Step a v) :=
    (comparison_iff ax.symm ay.symm).mp (s both)
  simp only [box,imp,nonmember_iff]
  exact ⟨fun v s => mt (h v s).1.mp,fun v s => mt (h v s).2.mp⟩

end
end OpenTuring.Calculus.GuardedHull.World
