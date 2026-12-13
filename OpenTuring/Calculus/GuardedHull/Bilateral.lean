module
public import OpenTuring.Calculus.GuardedHull.Protection

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.World
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop} {R : Rules P}
noncomputable section
variable {w v : World R} {i j k x y z a b c d : V}

private def test (side : Bool) (u x : V) := if side then cM x u else cM u x

private theorem forward {side : Bool} {u : V} (e : w.EqAt x y)
    (xu : x ≠ u) (yu : y ≠ u) (f : ¬ w.holds (test side u x)) : ¬ w.holds (test side u y) := by
  cases side
  · exact fun h => f ((e.forward u xu yu).1 h)
  · exact fun h => f ((e.forward u xu yu).2 h)

private theorem fixed {side : Bool} {u : V} (s : w.Step i v)
    (wi : w.holds i) (vi : v.holds i) (ix : i ≠ x) (iu : i ≠ u) :
    v.holds (test side u x) ↔ w.holds (test side u x) := by
  have atom {j k : V} (ij : i ≠ j) (ik : i ≠ k) :
      v.holds (cM j k) ↔ w.holds (cM j k) :=
    ⟨fun h => w.imp.mp (s.symm (v.imp.mp ((v.unpack ij ik).2.1) (v.imp.mpr fun _ => h))) wi,
     fun h => v.imp.mp (s (w.imp.mp ((w.unpack ij ik).2.1) (w.imp.mpr fun _ => h))) vi⟩
  cases side
  · exact atom iu ix
  · exact atom ix iu

private theorem reverse {u : V} (e : w.EqAt x y) (wx : w.holds x)
    (mark : w.Inc j k) (xj : x ≠ j) (xk : x ≠ k) (xu : x ≠ u) (yu : y ≠ u)
    (side : Bool) (fy : ¬ w.holds (test side u y)) : ¬ w.holds (test side u x) := by
  intro fx
  rcases e with rfl | neq
  · exact fy fx
  let f := test side u
  let g₀ := both (both (notCode (cE x y)) x) (both (f x) (notCode (f y)))
  have spec (o : World R) : o.holds g₀ ↔
      (¬ o.holds (cE x y) ∧ o.holds x) ∧ o.holds (f x) ∧ ¬ o.holds (f y) := by
    simp only [g₀,and_iff,neg]
  obtain ⟨d,hd,ed⟩ := fresh R (cI (f x) g₀) [x,y,j,k,u]
  simp at hd
  obtain ⟨o,r,eo⟩ := mark.copy y d
  have wd := (ed w).mpr (w.imp.mpr fun _ => (spec w).mpr ⟨⟨neq,wx⟩,fx,fy⟩)
  obtain ⟨od,mo⟩ := r.keep wd mark hd.2.2.1 hd.2.2.2.1
  have ofx : o.holds (f x) := (fixed r wd od hd.1 hd.2.2.2.2).mpr fx
  have og := o.imp.mp ((ed o).mp od) ofx
  have ofd := forward eo yu hd.2.2.2.2 ((spec o).mp og).2.2
  let g := both (both g₀ (notCode (cM j k))) (both (notCode (cE y d)) (notCode (f d)))
  have all (a : World R) : a.holds g ↔ (a.holds g₀ ∧ a.Inc j k) ∧
      ¬ a.holds (cE y d) ∧ ¬ a.holds (f d) := by simp [g,Inc,mark.1]
  have ok := (all o).mpr ⟨⟨og,mo⟩,eo.resolve_left (Ne.symm hd.2.1),ofd⟩
  have guard (a : World R) (h : a.holds g) : a.holds x ∧ a.Inc j k :=
    ⟨((spec a).mp ((all a).mp h).1.1).1.2,((all a).mp h).1.2⟩
  obtain ⟨c,hc,recov,v,s,z,vg,vs,sg,mc,vz,ez,hull⟩ := protect ok xj xk guard d [y]
  simp at hc
  have se : s.EqAt x y := .inr ((spec s).mp ((all s).mp sg).1.1).1.1
  have sd : s.EqAt y d := .inr ((all s).mp sg).2.1
  have dc := sd.left (se.left mc (Ne.symm hc.2.2)) (Ne.symm hc.2.1)
  have vx := (guard v vg).1
  have vdc := (Step.keep vs.symm (guard s sg).1 dc (Ne.symm hd.1) (Ne.symm hc.1)).2
  have zdc := (vz.keep vx vdc (Ne.symm hd.1) (Ne.symm hc.1)).2
  obtain ⟨zx,mz⟩ := vz.keep vx (guard v vg).2 xj xk
  have zxc := ez.left zdc (Ne.symm hc.1)
  have zfd : ¬ z.holds (f d) := fun h =>
    ((all v).mp vg).2.2 ((fixed vz vx zx (Ne.symm hd.1) xu).mp h)
  have zfx := forward ez hd.2.2.2.2 xu zfd
  have pair : z.holds (both (notCode (cM x c)) (notCode (f x))) :=
    and_iff.mpr ⟨neg.mpr zxc.2,neg.mpr zfx⟩
  obtain ⟨t,zt,th⟩ := local_diamond pair zx mz xj xk
  have tfx := neg.mp (and_iff.mp th).2
  have tm := (zt.keep zx mz xj xk).2
  have td := (ed t).mpr (t.imp.mpr fun h => (tfx h).elim)
  obtain ⟨l,tl,nc,_⟩ := hull.closed t zt ⟨Ne.symm hc.1,neg.mp (and_iff.mp th).1⟩
  obtain ⟨ld,lm⟩ := tl.keep td tm hd.2.2.1 hd.2.2.2.1
  have lfx := ((spec l).mp ((all l).mp (recov l lm nc)).1.1).2.1
  exact tfx ((fixed tl td ld hd.1 hd.2.2.2.2).mp lfx)

/-- Under the disjoint mark, primitive copy equality preserves both
incidence positions in both directions. -/
theorem EqAt.bilateral {u : V} (e : w.EqAt x y) (wx : w.holds x) (mark : w.Inc j k)
    (xj : x ≠ j) (xk : x ≠ k) (xu : x ≠ u) (yu : y ≠ u) :
    (w.Inc x u ↔ w.Inc y u) ∧ (w.Inc u x ↔ w.Inc u y) := by
  exact ⟨⟨fun h => e.left h yu,fun h => ⟨xu,reverse e wx mark xj xk xu yu true h.2⟩⟩,
    ⟨fun h => e.right h yu,fun h => ⟨xu.symm,reverse e wx mark xj xk xu yu false h.2⟩⟩⟩

end
end OpenTuring.Calculus.GuardedHull.World
