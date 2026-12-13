module
public import OpenTuring.Calculus.GuardedHull.Bilateral

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.World
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop} {R : Rules P}
noncomputable section
variable {w v : World R} {i j k x y z a b c d : V}

/-- Agreement against a single test site in both argument positions. -/
def Agree (w : World R) (x y i : V) :=
  (w.Inc x i ↔ w.Inc y i) ∧ (w.Inc i x ↔ w.Inc i y)

def same (x y : V) := both (cI x y) (cI y x)

def comparison (x y i : V) :=
  both (same (cM x i) (cM y i)) (same (cM i x) (cM i y))

theorem comparison_iff (xi : x ≠ i) (yi : y ≠ i) :
    w.holds (comparison x y i) ↔ w.Agree x y i := by
  simp [comparison,same,imp,Agree,Inc,xi,yi,xi.symm,yi.symm]
  tauto

theorem Agree.move (h : w.Agree x y d) (s : w.Step i v) (gi : Good R i)
    (ix : i ≠ x) (iy : i ≠ y) (id : i ≠ d) : v.Agree x y d := by
  unfold Agree
  rw [s.fixed (gi w) (gi v) ix id,s.fixed (gi w) (gi v) iy id,
    s.fixed (gi w) (gi v) id ix,s.fixed (gi w) (gi v) id iy]
  exact h

theorem Agree.via (h : w.Agree x y d) (e : w.EqAt i d) (wi : w.holds i)
    (m : w.Inc j k) (ij : i ≠ j) (ik : i ≠ k)
    (ix : i ≠ x) (iy : i ≠ y) (dx : d ≠ x) (dy : d ≠ y) :
    w.Agree x y i := by
  have l := e.bilateral wi m ij ik ix dx
  have r := e.bilateral wi m ij ik iy dy
  exact ⟨l.2.trans (h.1.trans r.2.symm), l.1.trans (h.2.trans r.1.symm)⟩

/-- Transport a coded comparison through one more good step. The fresh
proxy records a path back to the premise. It need not be good itself. -/
theorem through {g : V}
    (base : ∀ u : World R, u.Inc j k → u.holds g →
      ∀ t, t ≠ x → t ≠ y → t ≠ j → t ≠ k → u.Agree x y t)
    (m : w.Inc j k) (h : w.holds (dia i g)) (gi : Good R i)
    (ix : i ≠ x) (iy : i ≠ y) (ij : i ≠ j) (ik : i ≠ k)
    {t : V} (gt : Good R t) (tx : t ≠ x) (ty : t ≠ y) (tj : t ≠ j) (tk : t ≠ k) :
    w.Agree x y t := by
  obtain ⟨d,hd,ed⟩ := fresh R (dia i g) [x,y,j,k,i,t]
  simp at hd
  obtain ⟨v,r,e⟩ := m.copy t d
  obtain ⟨vd,mv⟩ := r.keep ((ed w).mpr h) m hd.2.2.1 hd.2.2.2.1
  obtain ⟨u,s,ug⟩ := diamond.mp ((ed v).mp vd)
  have mu := (s.keep (gi v) mv ij ik).2
  have agree := base u mu ug d hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
  have av := agree.move s.symm gi ix iy (Ne.symm hd.2.2.2.2.1)
  have atV := av.via e (gt v) mv tj tk tx ty hd.1 hd.2.1
  have dw := (ed w).mpr h
  unfold Agree
  rw [← r.fixed dw vd hd.1 hd.2.2.2.2.2,← r.fixed dw vd hd.2.1 hd.2.2.2.2.2,
      ← r.fixed dw vd hd.2.2.2.2.2 hd.1,← r.fixed dw vd hd.2.2.2.2.2 hd.2.1]
  exact atV

/-- A single coded premise witnesses agreement against all other sites.
A diamond extends that premise. Only the moving site needs a fresh copy,
since all other incidences persist directly. -/
def Mirrors (w : World R) (j k x y : V) : Prop :=
  ∃ g, w.holds g ∧ ∀ u : World R, u.Inc j k → u.holds g →
    ∀ t, t ≠ x → t ≠ y → u.Agree x y t

theorem Mirrors.test (h : w.Mirrors j k x y) (m : w.Inc j k)
    (ix : i ≠ x) (iy : i ≠ y) : w.Agree x y i := by
  obtain ⟨_,hg,e⟩ := h
  exact e w m hg i ix iy

theorem Mirrors.symm (h : w.Mirrors j k x y) : w.Mirrors j k y x := by
  obtain ⟨g,hg,e⟩ := h
  refine ⟨g,hg,fun u m hu t ty tx => ?_⟩
  have a := e u m hu t tx ty
  exact ⟨a.1.symm,a.2.symm⟩

theorem EqAt.mirrors (e : w.EqAt x y) (wx : w.holds x)
    (xj : x ≠ j) (xk : x ≠ k) : w.Mirrors j k x y := by
  rcases e with rfl | ne
  · exact ⟨x,wx,fun _ _ _ _ _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  refine ⟨both x (notCode (cE x y)),and_iff.mpr ⟨wx,neg.mpr ne⟩,?_⟩
  intro u mu hu t tx ty
  obtain ⟨ux,n⟩ := and_iff.mp hu
  exact EqAt.bilateral (.inr (neg.mp n)) ux mu xj xk tx.symm ty.symm

theorem Mirrors.step (h : w.Mirrors j k x y) (s : w.Step i v) (gi : Good R i)
    (ix : i ≠ x) (iy : i ≠ y) (ij : i ≠ j) (ik : i ≠ k) : v.Mirrors j k x y := by
  obtain ⟨g,hg,e⟩ := h
  refine ⟨dia i g,diamond.mpr ⟨w,s.symm,hg⟩,?_⟩
  intro u mu hu t tx ty
  by_cases it : i = t
  · subst t
    exact through (fun z mz hz d dx dy _ _ => e z mz hz d dx dy)
      mu hu gi ix iy ij ik gi ix iy ij ik
  obtain ⟨z,l,hz⟩ := diamond.mp hu
  exact (e z (l.keep (gi u) mu ij ik).2 hz t tx ty).move l.symm gi ix iy it

theorem EqAt.boxed (e : w.EqAt x y) (gx : Good R x) (m : w.Inc j k)
    (xj : x ≠ j) (xk : x ≠ k) (gi : Good R i)
    (ix : i ≠ x) (iy : i ≠ y) (ij : i ≠ j) (ik : i ≠ k) :
    w.holds (cQ i (comparison x y i)) := by
  refine box.mpr fun v s => (comparison_iff ix.symm iy.symm).mpr ?_
  exact ((e.mirrors (gx w) xj xk).step s gi ix iy ij ik).test (s.keep (gi w) m ij ik).2 ix iy

end
end OpenTuring.Calculus.GuardedHull.World
