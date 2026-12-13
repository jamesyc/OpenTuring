module
public import OpenTuring.Calculus.GuardedHull.Equality

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.World
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop} {R : Rules P}
noncomputable section
variable {w v : World R} {i j k x y z a b c d : V}

variable {n p : V}

/-- A binder that preserves the given mark in both directions. -/
structure Binder (R : Rules P) (j k x : V) : Prop where
  good : Good R x
  left : x ≠ j
  right : x ≠ k

theorem Binder.move (b : Binder R j k x) (m : w.Inc j k) (s : w.Step x v) :
    v.Inc j k := (s.keep (b.good w) m b.left b.right).2

theorem Binder.here (b : Binder R j k x) (m : w.Inc j k) (h : w.holds (cQ x p)) :
    w.holds p := local_box h (b.good w) m b.left b.right

def slice (p j x : V) :=
  let hit := notCode (cM j x)
  both p (cI hit (cQ x (cI p hit)))

theorem slice_iff (jx : j ≠ x) :
    w.holds (slice p j x) ↔ w.holds p ∧
      (w.Inc j x → ∀ u, w.Step x u → u.holds p → u.Inc j x) := by
  simp [slice,imp,box,Inc,jx]

/-- Use the two marker signs at consecutive copies. Even when the
matrix holds everywhere, its slice must fail somewhere. -/
theorem has_gap (m : w.Inc j k) (no : ¬ w.Inc j n) (bx : Binder R j k x)
    (bn : Binder R j k n) (xn : x ≠ n)
    (stable : Fixed R j k x (cQ x (slice p j x))) :
    ∃ v, w.Step x v ∧ ¬ v.holds (slice p j x) := by
  apply not_box.mp
  intro all
  obtain ⟨v,s,e⟩ := m.copy k x
  have mv := bx.move m s
  have yes := e.right mv bx.left
  have hv := (slice_iff bx.left.symm).mp (s all)
  obtain ⟨u,t,f⟩ := mv.copy n x
  have mu := bx.move mv t
  have up := ((slice_iff bx.left.symm).mp (t ((stable m s (bx.good w)).mp all))).1
  have uj := (f.mirrors (bn.good u) bn.left bn.right).test mu bn.left.symm bx.left.symm
  exact no ((s.fixed (bx.good w) (bx.good v) bx.left xn).mp
    ((t.fixed (bx.good v) (bx.good u) bx.left xn).mp (uj.2.mpr (hv.2 yes u t up))))

def found (p c x : V) := notCode (cQ x (cI p (cM x c)))
def coverage (p c x : V) := cQ x (cI p (found p c x))

theorem found_iff (xc : x ≠ c) :
    w.holds (found p c x) ↔ ∃ u, w.Step x u ∧ u.holds p ∧ u.Inc x c := by
  simp [found,not_box,imp,Inc,xc]

theorem found_here (bx : Binder R j k x) (m : w.Inc j k) (hp : w.holds p)
    (hit : w.Inc x c) : w.holds (found p c x) :=
  neg.mpr fun h => hit.2 (w.imp.mp (bx.here m h) hp)

theorem found_covers (bx : Binder R j k x) (m : w.Inc j k)
    (stable : Fixed R j k x (found p c x)) (h : w.holds (found p c x)) :
    w.holds (coverage p c x) :=
  box.mpr fun v s => v.imp.mpr fun _ => (stable m s (bx.good w)).mp h

/-- An actual failure of the slice label is exactly a slice witness.
Recover coverage of the original matrix even when the given point
fails the extra condition in the slice. -/
theorem recover_coverage (bx : Binder R j k x) (m : w.Inc j k)
    (ec : ∀ u : World R, u.holds c ↔ ¬ u.holds (slice p j x))
    (stable : Fixed R j k x (found p c x))
    (closed : Fixed R j k x (cQ x (notCode (slice p j x))))
    (h : w.holds (cover c x)) : w.holds (coverage p c x) := by
  refine box.mpr fun v s => v.imp.mpr fun vp => ?_
  by_contra bad
  have empty := mt (stable m s (bx.good w)).mp bad
  have none : w.holds (cQ x (notCode (slice p j x))) := by
    refine box.mpr fun u r => neg.mpr fun us => ?_
    have uc : ¬ u.holds c := fun a => (ec u).mp a us
    have f : u.holds (found p c x) := by
      apply neg.mpr
      intro no
      refine uc (u.imp.mp (r h) (box.mpr ?_))
      intro o t
      refine o.imp.mpr fun g => (ec o).mpr fun os => ?_
      have om := o.imp.mp (t no) ((slice_iff bx.left.symm).mp os).1
      exact (ec o).mp (o.imp.mp g om) os
    exact empty ((stable m r (bx.good w)).mpr f)
  have all := (closed m s (bx.good w)).mp none
  have vs : ¬ v.holds (slice p j x) := neg.mp (s none)
  apply vs
  refine (slice_iff bx.left.symm).mpr ⟨vp,fun _ o l op => ?_⟩
  by_contra n
  exact neg.mp (l all) ((slice_iff bx.left.symm).mpr ⟨op,fun y => (n y).elim⟩)

end
end OpenTuring.Calculus.GuardedHull.World
