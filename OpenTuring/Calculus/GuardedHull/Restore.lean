module
public import OpenTuring.Calculus.GuardedHull.Slice

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.World
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop} {R : Rules P}
noncomputable section
variable {w v : World R} {i j k x y z a b c d : V}

variable {p n : V}

def subsetTest (a x d : V) := cQ a (cI (cM a x) (cM a d))
def sourceTest (p c a x d : V) :=
  cQ d (cI p (notCode (cQ d (cI (subsetTest a x d) (coverage p c x)))))
def closure (p c a x d : V) := cQ x (cI (sourceTest p c a x d) (cM x c))
def denial (p c a x d : V) := cI (coverage p c x) (notCode (closure p c a x d))

/-- An active test coordinate can be copied into the ordinary binder.
The raw test in the hull may quantify over a label that is not good. -/
theorem subset_at (m : w.Inc j k) (ba : Binder R j k a)
    (ac : a ≠ c) (ax : a ≠ x) (ad : a ≠ d) (cx : c ≠ x) (cd : c ≠ d)
    (cj : c ≠ j) (ck : c ≠ k) (wc : w.holds c)
    (active : Fixed R j k a c) (stable : Fixed R j k c (subsetTest a x d)) (sub : w.holds (subsetTest a x d)) :
    w.holds (subsetTest c x d) := by
  refine box.mpr fun v s => v.imp.mpr fun vx => ?_
  obtain ⟨vc,mv⟩ := s.keep wc m cj ck
  obtain ⟨u,t,e⟩ := mv.copy c a
  have vu := t ((stable m s wc).mp sub)
  have mu := ba.move mv t
  have eq := e.mirrors ((active mv t (ba.good v)).mp vc) cj ck
  have ux : ¬ u.Inc a x := fun h => ((t.fixed (ba.good v) (ba.good u) ac ax).mp
    ((eq.test mu cx.symm ax.symm).1.mpr h)).2 vx
  have ud := u.imp.mp vu (by by_contra no; exact ux ⟨ax,no⟩)
  by_contra no
  have inc := (t.fixed (ba.good v) (ba.good u) ac ad).mpr ⟨cd,no⟩
  exact ((eq.test mu cd.symm ad.symm).1.mp inc).2 ud

/-- Only local independence facts about the formulas used by the
restoration. The proxy c itself need not be a good binder. -/
structure Stability (R : Rules P) (j k p c a x d : V) : Prop where
  foundX : Fixed R j k x (found p c x)
  coverX : Fixed R j k x (coverage p c x)
  emptyX : Fixed R j k x (cQ x (notCode (slice p j x)))
  proxyA : Fixed R j k a c
  testC : Fixed R j k c (subsetTest a x d)

/-- Recover both parts of the hull at the same endpoint. If d = x,
coverage moves directly. Otherwise an inactive proxy already supplies
the matrix, and an active one permits changing the subset test. -/
theorem restore (m : w.Inc j k) (ba : Binder R j k a) (bx : Binder R j k x)
    (bd : Binder R j k d) (ax : a ≠ x) (ad : a ≠ d) (ac : a ≠ c)
    (cx : c ≠ x) (cd : c ≠ d) (cj : c ≠ j) (ck : c ≠ k)
    (ec : ∀ u : World R, u.holds c ↔ ¬ u.holds (slice p j x))
    (stable : Stability R j k p c a x d) (h : Hull w c x d) :
    ¬ w.holds (denial p c a x d) := by
  have cov := recover_coverage bx m ec stable.foundX stable.emptyX h.covered
  have matrix (v : World R) (nc : ¬ v.holds c) : v.holds p :=
    ((slice_iff bx.left.symm).mp (not_not.mp (mt (ec v).mpr nc))).1
  intro bad
  apply neg.mp (w.imp.mp bad cov)
  refine box.mpr fun t s => t.imp.mpr fun hs => ?_
  by_contra no
  have mt' := bx.move m s
  have hit : t.Inc x c := ⟨cx.symm,no⟩
  obtain ⟨o,l,oc,cl⟩ := h.closed t s hit
  have mo := bd.move mt' l
  apply neg.mp (o.imp.mp (l hs) (matrix o oc))
  refine box.mpr fun u r => u.imp.mpr fun sub => ?_
  have mu := bd.move mo r
  by_cases dx : d = x
  · subst d
    have tc := (stable.coverX m s (bx.good w)).mp cov
    have oc' := (stable.coverX mt' l (bx.good t)).mp tc
    exact (stable.coverX mo r (bx.good o)).mp oc'
  by_cases uc : u.holds c
  · exact recover_coverage bx mu ec stable.foundX stable.emptyX
      (cl u r (subset_at mu ba ac ax ad cx cd cj ck uc stable.proxyA stable.testC sub))
  have moved := (l.keep (bd.good t) hit dx cd.symm).2
  have hu := (r.keep (bd.good o) moved dx cd.symm).2
  exact found_covers bx mu stable.foundX (found_here bx mu (matrix u uc) hu)

variable {q r t : V}

theorem Variant.refl : Variant R j k c a p p := fun _ _ _ => Iff.rfl

theorem Variant.imp (h : Variant R j k c a p q) (g : Variant R j k c a r t) :
    Variant R j k c a (cI p r) (cI q t) := by
  intro w m e
  rw [w.imp,w.imp,h m e,g m e]

theorem Variant.negate (h : Variant R j k c a p q) :
    Variant R j k c a (notCode p) (notCode q) := h.imp .refl

theorem denial_variant (bx : Binder R j k x) (bd : Binder R j k d)
    (ax : a ≠ x) (ad : a ≠ d) (cx : c ≠ x) (cd : c ≠ d) :
    Variant R j k c a (denial p c a x d) (denial p a a x d) := by
  have mem : Variant R j k c a (cM x c) (cM x a) := by
    intro w m e
    have test := (e.test m cx.symm ax.symm).2
    simpa [Inc,cx.symm,ax.symm] using test.not
  have underX {r t} (e : Variant R j k c a r t) :=
    e.all bx.good cx.symm ax.symm bx.left bx.right
  have underD {r t} (e : Variant R j k c a r t) :=
    e.all bd.good cd.symm ad.symm bd.left bd.right
  have cov : Variant R j k c a (coverage p c x) (coverage p a x) :=
    underX (.imp .refl (underX (.imp .refl mem)).negate)
  have src : Variant R j k c a (sourceTest p c a x d) (sourceTest p a a x d) :=
    underD (.imp .refl (underD (.imp .refl cov)).negate)
  exact cov.imp (underX (src.imp mem)).negate

/-- The common witness is obtained using the ordinary negation of the
slice. Its first step starts with an active label and an existing mark. -/
theorem take_hull (m : w.Inc j k) (no : ¬ w.Inc j n) (bn : Binder R j k n)
    (ba : Binder R j k a) (bx : Binder R j k x) (bd : Binder R j k d)
    (xn : x ≠ n) (ax : a ≠ x) (ad : a ≠ d)
    (fx : Fixed R j k x (cQ x (slice p j x)))
    (denX : Fixed R j k x (cQ a (denial p a a x d)))
    (bound : V)
    (freshness : ∀ c, bound < c → c ≠ j → c ≠ k → c ≠ x → c ≠ d → c ≠ a →
      (∀ u : World R, u.holds c ↔ ¬ u.holds (slice p j x)) →
      Stability R j k p c a x d ∧ Fixed R j k c (cQ a (denial p a a x d)) ∧
      Fixed R j k x (denial p c a x d) ∧ Fixed R j k a (denial p c a x d)) :
    ¬ w.holds (cQ a (denial p a a x d)) := by
  intro denied
  obtain ⟨v,s,gap⟩ := has_gap m no bx bn xn fx
  have mv := bx.move m s
  have dv := (denX m s (bx.good w)).mp denied
  obtain ⟨c,lt,e⟩ := pad R (notCode (slice p j x)) [bound,j,k,x,d,a].sum
  have far : ∀ {t}, t ∈ [bound,j,k,x,d,a] → t < c :=
    fun {_} h => lt_of_le_of_lt (List.single_le_sum (fun _ _ => by simp) _ h) lt
  have cj : c ≠ j := (far (by simp)).ne'
  have ck : c ≠ k := (far (by simp)).ne'
  have cx : c ≠ x := (far (by simp)).ne'
  have cd : c ≠ d := (far (by simp)).ne'
  have ca : c ≠ a := (far (by simp)).ne'
  have ec (u : World R) := (e u).trans neg
  obtain ⟨stable,fc,moveX,moveA⟩ := freshness c (far (by simp)) cj ck cx cd ca ec
  obtain ⟨o,z,l,h,_,hull⟩ := v.gate_path cx cd
  have vc := (ec v).mpr gap
  obtain ⟨oc,mo⟩ := l.keep vc mv cj ck
  have od := (fc mv l vc).mp dv
  obtain ⟨u,r,eq⟩ := mo.copy c a
  have mu := ba.move mo r
  have uc := (stable.proxyA mo r (ba.good o)).mp oc
  have ud := (denial_variant (p := p) bx bd ax ad cx cd mu (eq.mirrors uc cj ck)).mpr (r od)
  have denialO := (moveA mo r (ba.good o)).mpr ud
  exact restore (bx.move mo h) ba bx bd ax ad ca.symm cx cd cj ck ec stable hull
    ((moveX mo h (bx.good o)).mp denialO)

end
end OpenTuring.Calculus.GuardedHull.World
