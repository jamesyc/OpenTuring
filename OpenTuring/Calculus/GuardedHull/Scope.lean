module
public import OpenTuring.Calculus.GuardedHull.Encoding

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

namespace Embedding

abbrev ScopedAt (R : Rules P) (p i : V) :=
  Supported R (tag 0) (tag 1) p (fun t => t ≠ site i)

private theorem scope_iff (p i : V) :
    ScopedAt R p i ↔ ∃ z : V, output z = p ∧ Admitted R (tag 0) (tag 1) (wrap z) ∧
      free (site i) z = 0 := by
  constructor
  · rintro ⟨φ,e,adm,h⟩
    exact ⟨φ.raw,e,adm,congrArg PAM.raw (h _ (not_not.mpr rfl))⟩
  rintro ⟨z,e,adm,h⟩
  refine ⟨wrap z,e,adm,fun t n => ?_⟩
  rw [not_not.mp n]
  exact PAM.ext h

theorem site_defined : ℒₒᵣ-function₁ (site (V := V)) :=
  function_raw (site_fun (paFun_proj 0)).toFinite

def image (z : V) := translate (wrap z)

theorem image_defined : ℒₒᵣ-function₁ (image (V := V)) :=
  function_raw ((encoding V).formula_defined (paFun_proj 0)).toFinite

private theorem scope_defined (defP : ℒₒᵣ-predicate P) :
    ℒₒᵣ-predicate (fun z : V => ∀ i, z ≤ i → ScopedAt R (image z) i) := by
  let := defP
  let := site_defined (V := V)
  let := image_defined (V := V)
  simp only [scope_iff,adm_iff]
  definability

private theorem truth (R : Rules P) (i : V) : ScopedAt R 0 i := by
  refine ⟨fMemA (wrap (tag 0)) (wrap (tag 0)),by simp [nonmember],by simp [Admitted],?_⟩
  intro t n
  rw [not_not.mp n]
  simp [wrap_inj,apart i (show (0 : V) < 4 by simp)]

private theorem test (R : Rules P) {x y i : V} (xi : x ≠ i) (yi : y ≠ i) :
    ScopedAt R (inequality (tag 3) (site x) (site y)) i := by
  have xt := apart x Exponential.three_lt_four
  have yt := apart y Exponential.three_lt_four
  have f {a b : V} (ne : a ≠ b) := Supported.atom (j := tag 0) (k := tag 1) (R := R) ne
  have ab := ((f xt).arrow (f yt)).conj ((f yt).arrow (f xt))
  have ba := ((f xt.symm).arrow (f yt.symm)).conj ((f yt.symm).arrow (f xt.symm))
  refine (((ab.conj ba).close (reserved R (by simp))).negate).weaken ?_
  intro t ht eq
  subst t
  simp [site_injective.eq_iff,Ne.symm xi,Ne.symm yi] at ht

/-- Free labels in a translated formula come from smaller source codes.
In particular the matrix named by a hull index cannot mention its binder. -/
theorem scoped_at (R : Rules P) (defP : ℒₒᵣ-predicate P) (p : PAM V) :
    ScopedAt R (translate p) p.raw := by
  refine OpenTuring.ArithmeticModel.order_induction (scope_defined (R := R) defP)
    ?_ p.raw p.raw le_rfl
  intro z ih i zi
  unfold image
  by_cases small : wrap z < 4
  · rw [atom small]
    split
    · exact truth R i
    · exact Supported.bot.weaken (by simp)
  have big := le_of_not_gt small
  have l : (fstC (PAM V) ((wrap z - 4) / 4)).raw < z := wrap_lt.mp (fstC_sub4_ltR big)
  have r : (sndC (PAM V) ((wrap z - 4) / 4)).raw < z := wrap_lt.mp (sndC_sub4_ltR big)
  have hl := ih _ l i (le_trans l.le zi)
  have hr := ih _ r i (le_trans r.le zi)
  have li := (lt_of_lt_of_le l zi).ne
  have ri := (lt_of_lt_of_le r zi).ne
  rcases code_casesA big with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩
  · rw [e,imp]
    exact (hl.arrow hr).weaken (by simp)
  · rw [e,all]
    exact (hl.close (binder R _)).weaken (by simp)
  · rw [e,mem,nonmember]
    split
    · exact truth R i
    next ne =>
      refine (Supported.atom (Ne.symm ne)).weaken ?_
      intro t ht eq
      subst t
      simp only [site_injective.eq_iff] at ht
      exact ht.elim ri.symm li.symm
  · rw [e,ne]
    exact test R li ri

end Embedding

end
end OpenTuring.Calculus.GuardedHull.World
