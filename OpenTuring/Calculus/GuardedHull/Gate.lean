module
public import OpenTuring.Calculus.GuardedHull.World

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.World
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop} {R : Rules P}
noncomputable section
variable {w v : World R} {i j k x y z a b c d : V}

/-- Incidence and copy equality have prescribed diagonal values.
No assertion is made about raw diagonal atoms. -/
def Inc (w : World R) (x y : V) := x ≠ y ∧ ¬ w.holds (cM x y)
def EqAt (w : World R) (x y : V) := x = y ∨ ¬ w.holds (cE x y)
def Good (R : Rules P) (x : V) := ∀ w : World R, w.holds x

/-- Reading the bundled axiom at a classical world gives all three
consequences with exactly the original freshness conditions. -/
theorem unpack (w : World R) (ad : a ≠ x) (ah : a ≠ y) :
    w.holds (congruence a x y) ∧ w.holds (vacuity a x y) ∧ ¬ w.holds (core a x y) := by
  have h := w.thm (R.guarded ad ah)
  change w.holds (cI (cI (congruence a x y) (cI (vacuity a x y) (core a x y))) (1+1)) at h
  simp only [imp] at h
  have := w.bot
  tauto

theorem Step.keep (s : w.Step i v) (hi : w.holds i) (m : w.Inc j k)
    (ij : i ≠ j) (ik : i ≠ k) : v.holds i ∧ v.Inc j k := by
  have bad : ¬ (v.holds i → v.holds (cM j k)) := fun h =>
    m.2 (w.imp.mp (s.symm (v.imp.mp ((v.unpack ij ik).2.1) (v.imp.mpr h))) hi)
  push Not at bad
  exact ⟨bad.1,m.1,bad.2⟩

theorem Step.fixed (s : w.Step i v) (hi : w.holds i) (vi : v.holds i)
    (ij : i ≠ j) (ik : i ≠ k) : v.Inc j k ↔ w.Inc j k :=
  ⟨fun m => (Step.keep s.symm vi m ij ik).2,fun m => (s.keep hi m ij ik).2⟩

theorem EqAt.forward (h : w.EqAt x y) (z : V) (xz : x ≠ z) (yz : y ≠ z) :
    (w.holds (cM z y) → w.holds (cM z x)) ∧ (w.holds (cM y z) → w.holds (cM x z)) := by
  rcases h with rfl | h
  · exact ⟨id,id⟩
  have r := (w.unpack yz.symm xz.symm).1
  simp only [congruence,Scheme.congruence,imp] at r
  tauto

theorem EqAt.left (e : w.EqAt x y) (m : w.Inc x z) (yz : y ≠ z) : w.Inc y z :=
  ⟨yz,fun h => m.2 ((e.forward z m.1 yz).2 h)⟩

theorem EqAt.right (e : w.EqAt x y) (m : w.Inc z x) (yz : y ≠ z) : w.Inc z y :=
  ⟨yz.symm,fun h => m.2 ((e.forward z m.1.symm yz).1 h)⟩

theorem not_box {p : V} : ¬ w.holds (cQ i p) ↔ ∃ v, w.Step i v ∧ ¬ v.holds p := by
  rw [box]; push Not; rfl

/-- The two properties hold at the very same endpoint. -/
structure Hull (w : World R) (c x d : V) : Prop where
  covered : w.holds (cover c x)
  closed : ∀ t : World R, w.Step x t → t.Inc x c →
    ∃ o, t.Step d o ∧ ¬ o.holds c ∧
      ∀ u, o.Step d u → u.holds (cQ c (cI (cM c x) (cM c d))) → u.holds (cover c x)

theorem Hull.take (h : Hull w c x d) (cx : c ≠ x)
    (s : w.Step x v) (bad : ¬ v.holds c) :
    ∃ u, v.Step x u ∧ ¬ u.holds c ∧ u.Inc x c := by
  have no : ¬ v.holds (cQ x (cI (cI (cM x c) c) c)) :=
    fun f => bad (v.imp.mp (s h.covered) f)
  obtain ⟨u,r,k⟩ := not_box.mp no
  simp only [imp] at k
  exact ⟨u,r,by tauto,cx.symm,by tauto⟩

theorem gate_path (w : World R) (cx : c ≠ x) (cd : c ≠ d) :
    ∃ v z, w.Step c v ∧ v.Step x z ∧ ¬ z.holds (cE d x) ∧ Hull z c x d := by
  have bad : ¬ w.holds (core c x d) := (w.unpack cx cd).2.2
  unfold core Scheme.core at bad
  obtain ⟨v,hv,bad⟩ := not_box.mp bad
  obtain ⟨z,hz,bad⟩ := not_box.mp bad
  simp only [imp] at bad
  push Not at bad
  refine ⟨v,z,hv,hz,bad.2.2,bad.2.1,?_⟩
  intro t st m
  have no := fun k => m.2 (t.imp.mp (st bad.1) k)
  obtain ⟨o,r,k⟩ := not_box.mp no
  rw [imp] at k
  push Not at k
  exact ⟨o,r,k.2,fun u e a => (u.imp.mp (e k.1)) a⟩

/-- A mark forces a copy on an actual successor, even when d = x. -/
theorem Inc.copy (m : w.Inc j k) (d x : V) : ∃ v, w.Step x v ∧ v.EqAt d x := by
  obtain ⟨c,lt,same⟩ := pad R (cQ x (cE d x)) (cI j (cI k (cI d x)))
  have cj := lt_trans (left_lt _ _) lt
  have l := lt_trans (right_lt _ _) lt
  have ck := lt_trans (left_lt _ _) l
  have r := lt_trans (right_lt _ _) l
  obtain ⟨v,z,hv,hz,e,_⟩ := w.gate_path (lt_trans (right_lt _ _) r).ne'
    (lt_trans (left_lt _ _) r).ne'
  have no : ¬ w.holds (cQ x (cE d x)) := fun h =>
    e (hz ((same v).mp (hv.keep ((same w).mpr h) m cj.ne' ck.ne').1))
  obtain ⟨t,ht,he⟩ := not_box.mp no
  exact ⟨t,ht,.inr he⟩

end
end OpenTuring.Calculus.GuardedHull.World
