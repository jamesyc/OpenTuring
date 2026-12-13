module
public import OpenTuring.Calculus.GuardedHull.Substitution

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.World
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop} {R : Rules P}
noncomputable section
variable {w v : World R} {i j k x y z a b c d : V}

open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.NativePA OpenTuring.Arithmetic.NativePA.Pairing
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
local instance : PAModel V := model
open scoped Classical
open OpenTuring.Calculus.GuardedHull.World.Matrix

/-- An upper bound on the free labels of a numerical formula, witnessed
by an internal matrix. No decoding into an external syntax tree. -/
def Supported (R : Rules P) (j k p : V) (S : V → Prop) : Prop :=
  ∃ φ : PAM V, render φ = p ∧ Admitted R j k φ ∧
    ∀ i, ¬ S i → hasFreeA (wrap i) φ = 0

namespace Supported
variable {S T : V → Prop} {p q : V}

theorem fixed (h : Supported R j k p S) (defP : ℒₒᵣ-predicate P) (jk : j ≠ k)
    (ij : i ≠ j) (ik : i ≠ k) (n : ¬ S i) : Fixed R j k i p := by
  obtain ⟨φ,rfl,adm,f⟩ := h
  exact Matrix.vacuity defP jk adm ij ik (f i n)

theorem close (h : Supported R j k p S) (b : Binder R j k i) :
    Supported R j k (cQ i p) (fun z => z ≠ i ∧ S z) := by
  obtain ⟨φ,rfl,adm,f⟩ := h
  refine ⟨fAllA (wrap i) φ,by simp,admitted_all.mpr ⟨b,adm⟩,?_⟩
  intro z n
  by_cases zi : z = i
  · simp [zi]
  simp [f z (fun h => n ⟨zi,h⟩)]

theorem arrow (h : Supported R j k p S) (g : Supported R j k q T) :
    Supported R j k (cI p q) (fun z => S z ∨ T z) := by
  obtain ⟨φ,rfl,adm,f⟩ := h
  obtain ⟨ψ,rfl,adm',f'⟩ := g
  refine ⟨fImpA φ ψ,by simp,admitted_imp.mpr ⟨adm,adm'⟩,fun i n => ?_⟩
  simp [f i (mt Or.inl n),f' i (mt Or.inr n)]

theorem bot : Supported R j k (1+1) (fun _ => False) :=
  ⟨fBotA V,Matrix.bot,by simp [Admitted],by simp⟩

theorem negate (h : Supported R j k p S) : Supported R j k (notCode p) S := by
  simpa [notCode] using h.arrow bot

theorem conj (h : Supported R j k p S) (g : Supported R j k q T) :
    Supported R j k (both p q) (fun z => S z ∨ T z) :=
  (h.arrow g.negate).negate

theorem atom (xy : x ≠ y) : Supported R j k (cM x y) (fun z => z = x ∨ z = y) := by
  refine ⟨fMemA (wrap y) (wrap x),by simp [nonmember,xy.symm],by simp [Admitted],?_⟩
  intro i n
  simp [wrap_inj,mt Or.inl n,mt Or.inr n]

theorem sliced (h : Supported R j k p S) (bx : Binder R j k x) :
    Supported R j k (slice p j x)
      (fun i => S i ∨ (i = j ∨ i = x) ∨ i ≠ x ∧ (S i ∨ i = j ∨ i = x)) :=
  let hit := (atom (R := R) (j := j) (k := k) bx.left.symm).negate
  h.conj (hit.arrow ((h.arrow hit).close bx))

theorem witness (h : Supported R j k p S) (bx : Binder R j k x) (xc : x ≠ c) :
    Supported R j k (found p c x) (fun i => i ≠ x ∧ (S i ∨ i = x ∨ i = c)) :=
  ((h.arrow (atom xc)).close bx).negate

theorem subset (ba : Binder R j k a) (ax : a ≠ x) (ad : a ≠ d) :
    Supported R j k (subsetTest a x d)
      (fun i => i ≠ a ∧ ((i = a ∨ i = x) ∨ i = a ∨ i = d)) :=
  ((atom ax).arrow (atom ad)).close ba

theorem weaken (h : Supported R j k p S) (le : ∀ i, S i → T i) :
    Supported R j k p T := by
  obtain ⟨φ,h,a,f⟩ := h
  exact ⟨φ,h,a,fun i n => f i (mt (le i) n)⟩

theorem denied (h : Supported R j k p S) (ba : Binder R j k a)
    (bx : Binder R j k x) (bd : Binder R j k d) (ax : a ≠ x) (ad : a ≠ d) (xc : x ≠ c) :
    Supported R j k (denial p c a x d) (fun i => i ≠ x ∧ (S i ∨ i = c)) := by
  have cov := (h.arrow (h.witness bx xc)).close bx
  have sub := subset ba ax ad
  have src := (h.arrow ((sub.arrow cov).close bd).negate).close bd
  have cl := (src.arrow (atom xc)).close bx
  refine (cov.arrow cl.negate).weaken ?_
  intro i hi
  tauto

end Supported

/-- The witness label has no free occurrence in its own matrix.
All the independence requirements of the restoration now follow
from internal substitution and depth induction. -/
theorem hull_witness {n p : V} (defP : ℒₒᵣ-predicate P)
    (m : w.Inc j k) (no : ¬ w.Inc j n) (bn : Binder R j k n)
    (ba : Binder R j k a) (bx : Binder R j k x) (bd : Binder R j k d)
    (xn : x ≠ n) (ax : a ≠ x) (ad : a ≠ d)
    (h : Supported R j k p (fun i => i ≠ a)) :
    ¬ w.holds (cQ a (denial p a a x d)) := by
  obtain ⟨φ,rfl,adm,f⟩ := h
  have fa := f a (by simp)
  let p := render φ
  have base : Supported R j k p (fun i => i ≠ a) := ⟨φ,rfl,adm,f⟩
  have sl := base.sliced bx
  have den := (base.denied ba bx bd ax ad ax.symm).close ba
  refine take_hull m no bn ba bx bd xn ax ad
    ((sl.close bx).fixed defP m.1 bx.left bx.right (by simp))
    (den.fixed defP m.1 bx.left bx.right (by simp)) (freshVarA φ).raw ?_
  intro c far cj ck cx cd ca ec
  have fc := hasFreeA_eq_zero_of_ge (wrap_lt.mpr far).le
  have fresh : Supported R j k p (fun i => i ≠ a ∧ i ≠ c) := by
    refine ⟨φ,rfl,adm,fun i hi => ?_⟩
    by_cases ia : i = a
    · rwa [ia]
    rwa [show i = c from by_contra fun ic => hi ⟨ia,ic⟩]
  have hit := fresh.witness bx cx.symm
  have cov := (fresh.arrow hit).close bx
  have guarded := (fresh.denied ba bx bd ax ad ax.symm).close ba
  have alt := fresh.denied ba bx bd ax ad cx.symm
  have sa := sl.fixed defP m.1 ba.left ba.right (by simp [ba.left,ax])
  refine ⟨⟨hit.fixed defP m.1 bx.left bx.right (by simp),
    cov.fixed defP m.1 bx.left bx.right (by simp),
    (sl.negate.close bx).fixed defP m.1 bx.left bx.right (by simp),?_,
    (Supported.subset ba ax ad).fixed defP m.1 cj ck (by simp [ca,cx,cd])⟩,
    guarded.fixed defP m.1 cj ck (by simp [ca]),
    alt.fixed defP m.1 bx.left bx.right (by simp),
    alt.fixed defP m.1 ba.left ba.right (by simp [ca.symm])⟩
  intro u v mu s ua
  exact (ec u).trans ((sa mu s ua).not.trans (ec v).symm)

end
end OpenTuring.Calculus.GuardedHull.World
