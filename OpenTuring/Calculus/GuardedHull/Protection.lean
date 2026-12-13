module
public import OpenTuring.Calculus.GuardedHull.Gate

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.World
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop} {R : Rules P}
noncomputable section
variable {w v : World R} {i j k x y z a b c d : V}

theorem fresh (R : Rules P) (p : V) (xs : List V) :
    ∃ c, c ∉ xs ∧ ∀ w : World R, w.holds c ↔ w.holds p := by
  obtain ⟨c,lt,h⟩ := pad R p xs.sum
  exact ⟨c,fun m => lt.not_ge (List.single_le_sum (fun _ _ => by simp) _ m),h⟩

theorem good_fresh (R : Rules P) (xs : List V) : ∃ i, i ∉ xs ∧ Good R i := by
  obtain ⟨i,h,e⟩ := fresh R 0 xs
  exact ⟨i,h,fun w => (e w).mpr (w.thm R.zero)⟩

def pop (a b : V) := dia a (dia b (notCode (cM a b)))

theorem Inc.pop_of (m : w.Inc j k) (ga : Good R a) (gb : Good R b) (ab : a ≠ b)
    (aj : a ≠ j) (ak : a ≠ k) (bk : b ≠ k) :
    w.holds (pop a b) := by
  obtain ⟨u,ra,e⟩ := m.copy j a
  have mk := e.left (ra.keep (ga w) m aj ak).2 ak
  obtain ⟨v,rb,f⟩ := mk.copy k b
  have last := f.right (rb.keep (gb u) mk ab.symm bk).2 ab.symm
  exact diamond.mpr ⟨u,ra,diamond.mpr ⟨v,rb,neg.mpr last.2⟩⟩

/-- At a marked world, use fresh labels for the return path itself.
Both copies preserve the return formula, and the new mark avoids the
labels used on the way back. -/
private theorem Inc.relocate (m : w.Inc a b) {p : V} (hp : w.holds p) (i : V) :
    ∃ (u : World R) (d t : V), u.holds p ∧ u.Inc d t ∧ d ∉ [a,b,i] ∧ t ∉ [a,b,i] := by
  obtain ⟨d,hd,ed⟩ := fresh R p [a,b,i]
  obtain ⟨v,r,e⟩ := m.copy a d
  obtain ⟨t,ht,et⟩ := fresh R p [a,b,i,d]
  have td : t ∉ [a,b,i] := fun h => ht (List.mem_append_left [d] h)
  have dh := hd
  simp at dh ht
  obtain ⟨hv,mv⟩ := r.keep ((ed w).mpr hp) m dh.1 dh.2.1
  have m' := e.left mv dh.2.1
  obtain ⟨u,s,f⟩ := m'.copy b t
  obtain ⟨hu,mu⟩ := s.keep ((et v).mpr ((ed v).mp hv)) m' ht.2.2.2 ht.2.1
  exact ⟨u,d,t,(et u).mp hu,f.right mu ht.2.2.2,hd,td⟩

theorem Step.active (s : w.Step i v) (ga : Good R a) (gb : Good R b)
    (ab : a ≠ b) (populated : w.holds (pop a b)) (hi : w.holds i) : v.holds i := by
  by_contra no
  let h := both i (dia i (notCode i))
  have here : w.holds h := and_iff.mpr ⟨hi,diamond.mpr ⟨v,s,neg.mpr no⟩⟩
  obtain ⟨u,r,hu⟩ := diamond.mp populated
  obtain ⟨z,l,hz⟩ := diamond.mp hu
  have back : z.holds (dia b (dia a h)) :=
    diamond.mpr ⟨u,l.symm,diamond.mpr ⟨w,r.symm,here⟩⟩
  obtain ⟨o,d,t,ret,m,hd,ht⟩ := Inc.relocate (w := z) ⟨ab,neg.mp hz⟩ back i
  simp at hd ht
  obtain ⟨j,rj,hj⟩ := diamond.mp ret
  obtain ⟨k,rk,hk⟩ := diamond.mp hj
  have mj := (rj.keep (gb o) m (Ne.symm hd.2.1) (Ne.symm ht.2.1)).2
  have mk := (rk.keep (ga j) mj (Ne.symm hd.1) (Ne.symm ht.1)).2
  obtain ⟨ik,diaK⟩ := and_iff.mp hk
  obtain ⟨y,ry,hy⟩ := diamond.mp diaK
  exact neg.mp hy (ry.keep ik mk (Ne.symm hd.2.2) (Ne.symm ht.2.2)).1

/-- The two successors share a predecessor. One realizes the protected
predicate inside the hull, the other supplies its closure and copy. -/
theorem protect {g : V} (hw : w.holds g) (xj : x ≠ j) (xk : x ≠ k)
    (guard : ∀ u : World R, u.holds g → u.holds x ∧ u.Inc j k)
    (d : V) (avoid : List V) :
    ∃ c, c ∉ x :: d :: avoid ∧
      (∀ u : World R, u.Inc j k → ¬ u.holds c → u.holds g) ∧
      ∃ v s z : World R, v.holds g ∧ v.Step x s ∧ s.holds g ∧ s.Inc x c ∧
        v.Step x z ∧ z.EqAt d x ∧ Hull z c x d := by
  obtain ⟨a,ha,ga⟩ := good_fresh R [x,j,k]
  obtain ⟨b,hb,gb⟩ := good_fresh R [x,j,k,a]
  obtain ⟨c,hc,ec⟩ := fresh R (both (pop a b) (notCode g)) (a::b::x::d::avoid)
  simp at ha hb hc
  have ab := Ne.symm hb.2.2.2
  have recover (u : World R) (m : u.Inc j k) (nc : ¬ u.holds c) : u.holds g := by
    by_contra no
    exact nc ((ec u).mpr (and_iff.mpr
      ⟨m.pop_of ga gb ab ha.2.1 ha.2.2 hb.2.2.1,neg.mpr no⟩))
  obtain ⟨v,z,r,l,e,h⟩ := w.gate_path hc.2.2.1 hc.2.2.2.1
  have nv : ¬ v.holds c := by
    intro vc
    have popV := (and_iff.mp ((ec v).mp vc)).1
    have wc := Step.active r.symm ga gb ab popV vc
    exact neg.mp (and_iff.mp ((ec w).mp wc)).2 hw
  obtain ⟨s,st,ns,m⟩ := h.take hc.2.2.1 l.symm nv
  have gs : s.holds g := by
    by_contra no
    have ps := m.pop_of ga gb ab ha.1 (Ne.symm hc.1) (Ne.symm hc.2.1)
    exact ns ((ec s).mpr (and_iff.mpr ⟨ps,neg.mpr no⟩))
  obtain ⟨sx,mark⟩ := guard s gs
  have mv := (Step.keep st.symm sx mark xj xk).2
  exact ⟨c,by simpa using hc.2.2,recover,v,s,z,recover v mv nv,st,gs,m,l,.inr e,h⟩

theorem local_diamond {p : V} (hp : w.holds p) (hi : w.holds i) (m : w.Inc j k)
    (ij : i ≠ j) (ik : i ≠ k) : ∃ v, w.Step i v ∧ v.holds p := by
  by_contra no
  have bad : w.holds (cQ i (notCode p)) :=
    box.mpr fun v r => neg.mpr fun h => no ⟨v,r,h⟩
  let g := both (both p (cQ i (notCode p))) (both i (notCode (cM j k)))
  have spec (u : World R) : u.holds g ↔
      (u.holds p ∧ u.holds (cQ i (notCode p))) ∧ u.holds i ∧ u.Inc j k := by
    simp [g,Inc,m.1]
  have hw := (spec w).mpr ⟨⟨hp,bad⟩,hi,m⟩
  obtain ⟨_,_,_,v,s,_,vg,r,sg,_⟩ := protect hw ij ik (fun u h => ((spec u).mp h).2) i []
  exact neg.mp (r ((spec v).mp vg).1.2) ((spec s).mp sg).1.1

theorem local_box {p : V} (boxp : w.holds (cQ i p)) (hi : w.holds i) (m : w.Inc j k)
    (ij : i ≠ j) (ik : i ≠ k) : w.holds p := by
  by_contra no
  obtain ⟨_,s,h⟩ := local_diamond (neg.mpr no) hi m ij ik
  exact neg.mp h (s boxp)

end
end OpenTuring.Calculus.GuardedHull.World
