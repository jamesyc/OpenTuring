module
public import OpenTuring.Calculus.GuardedHull.Internal
public import OpenTuring.Arithmetic.NativePA.Pairing
public import OpenTuring.ClassicalProof.Arithmetic.Internal.Hilbert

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
namespace Matrix

variable {φ ψ : PAM V}

private theorem variant_mem (a b : V) (da : d ≠ a) (db : d ≠ b) :
    Variant R j k x d (nonmember a b)
      (nonmember (if a = x then d else a) (if b = x then d else b)) := by
  intro w m e
  simp only [nonmember_iff]
  by_cases ax : a = x
  · subst a
    by_cases bx : b = x
    · simp [bx,Inc]
    simpa [bx] using (e.test m bx db.symm).2.not
  by_cases bx : b = x
  · subst b
    simpa [ax] using (e.test m ax da.symm).1.not
  simp [ax,bx]

theorem cases (φ : PAM V) :
    fTagA φ = 0 ∨ (∃ x y, φ = fEqA x y) ∨ (∃ x y : V, φ = fMemA (wrap x) (wrap y)) ∨
      (∃ x y, φ = fPredA x y) ∨ (∃ p q, φ = fImpA p q) ∨
      ∃ x : V, ∃ p, φ = fAllA (wrap x) p := by
  rcases fCasesA φ with h|h|h|h|h|h
  · exact .inl h
  · exact .inr (.inl ⟨_,_,h⟩)
  · exact .inr (.inr (.inl ⟨(fArg1A φ).raw,(fArg2A φ).raw,h⟩))
  · exact .inr (.inr (.inr (.inl ⟨_,_,h⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_,_,h⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨(fArg1A φ).raw,_,h⟩))))

theorem pure_congr (defP : ℒₒᵣ-predicate P) (jk : j ≠ k) (h : Admitted R j k φ)
    (xd : x ≠ d) (df : hasFreeA (wrap d) φ = 0) (db : hasBoundA (wrap d) φ = 0) :
    Variant R j k x d (render φ) (render (substA (wrap x) (wrap d) φ)) := by
  refine OpenTuring.ArithmeticModel.order_induction (variant_defined (R := R) defP jk)
    ?_ φ.raw h x d xd df db
  intro z ih
  change Admitted R j k (wrap z) → ∀ i a, i ≠ a → hasFreeA (wrap a) (wrap z) = 0 →
    hasBoundA (wrap a) (wrap z) = 0 →
    Variant R j k i a (render (wrap z)) (render (substA (wrap i) (wrap a) (wrap z)))
  generalize hz : wrap z = t
  have rec' (u : PAM V) (lt : u < t) := ih u.raw (wrap_lt.mp (by rw [hz]; exact lt))
  intro adm i a ia af ab
  rcases cases t with zeroTag | ⟨l,r,rfl⟩ | ⟨l,r,rfl⟩ | ⟨l,r,rfl⟩ | ⟨l,r,rfl⟩ | ⟨b,u,rfl⟩
  · rw [substA_of_fTag_zero zeroTag]; exact .refl
  · rw [substA_eq,eq,eq]; exact .refl
  · simp [wrap_inj] at af
    simp only [substA_mem,mem,wrap_inj,wrap_raw,apply_ite PAM.raw]
    exact variant_mem l r af.1 af.2
  · rw [substA_pred,pred,pred]; exact .refl
  · rw [substA_imp,imp,imp]
    rw [admitted_imp] at adm
    simp only [hasFreeA_imp,hasBoundA_imp,bOrA_zero_iff] at af ab
    exact (rec' l (lt_fImpA_left _ _) adm.1 i a ia af.1 ab.1).imp
      (rec' r (lt_fImpA_right _ _) adm.2 i a ia af.2 ab.2)
  · simp only [substA_all,wrap_inj]
    split
    · exact .refl
    next bi =>
      rw [admitted_all] at adm
      simp [wrap_inj] at ab
      simp [wrap_inj,ab.1] at af
      rw [all,all]
      exact (rec' u (lt_fAllA_right _ _) adm.2 i a ia af ab.2).all
        adm.1.good bi (Ne.symm ab.1) adm.1.left adm.1.right

private theorem smaller_imp (φ ψ : PAM V) :
    cFormDepthA φ < cFormDepthA (fImpA φ ψ) ∧ cFormDepthA ψ < cFormDepthA (fImpA φ ψ) := by
  rw [cFormDepthA_imp]
  exact ⟨lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _),
    lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _)⟩

theorem vacuity (defP : ℒₒᵣ-predicate P) (jk : j ≠ k) (h : Admitted R j k φ)
    (ij : i ≠ j) (ik : i ≠ k) (unused : hasFreeA (wrap i) φ = 0) :
    Fixed R j k i (render φ) := by
  refine OpenTuring.ArithmeticModel.order_induction (fixed_defined (R := R) defP jk)
    ?_ (cFormDepthA φ).raw φ.raw rfl h i ij ik unused
  intro n ih z depthZ
  change Admitted R j k (wrap z) → ∀ t, t ≠ j → t ≠ k → hasFreeA (wrap t) (wrap z) = 0 →
    Fixed R j k t (render (wrap z))
  unfold depth at depthZ
  generalize hz : wrap z = u at depthZ ⊢
  have rec' (v : PAM V) (lt : cFormDepthA v < cFormDepthA u) :=
    ih (cFormDepthA v).raw (by rw [← depthZ]; exact wrap_lt.mp lt) v.raw rfl
  intro adm t tj tk tf
  have bottom : Fixed R j k t (1+1) :=
    fun w v _ _ _ => iff_of_false w.bot v.bot
  rcases cases u with zeroTag | ⟨l,r,rfl⟩ | ⟨l,r,rfl⟩ | ⟨l,r,rfl⟩ | ⟨l,r,rfl⟩ | ⟨b,v,rfl⟩
  · rw [zero zeroTag]; exact bottom
  · rw [eq]; exact bottom
  · simp [wrap_inj] at tf
    intro w v m s wt
    simp only [mem,wrap_raw,nonmember_iff,s.fixed wt (s.keep wt m tj tk).1 tf.2 tf.1]
  · rw [pred]; exact bottom
  · rw [imp]
    rw [admitted_imp] at adm
    rw [hasFreeA_imp,bOrA_zero_iff] at tf
    intro w v m s wt
    rw [w.imp,v.imp]
    exact imp_congr (rec' l (smaller_imp l r).1 adm.1 t tj tk tf.1 m s wt)
      (rec' r (smaller_imp l r).2 adm.2 t tj tk tf.2 m s wt)
  · rw [admitted_all] at adm
    rw [all,wrap_raw]
    refine fixed_all adm.1.good adm.1.left adm.1.right tj tk (freshVarA v).raw ?_
    intro y lt yj yk yb yt
    have far : freshVarA v ≤ wrap y := (wrap_lt.mpr lt).le
    have fy := hasFreeA_eq_zero_of_ge far
    have by' := hasBoundA_eq_zero_of_ge far
    have ne := mt wrap_inj.mp (Ne.symm yb)
    let sub := substA (wrap b) (wrap y) v
    have fs := hasFreeA_substA_self (x := wrap b) ne by'
    have ft : hasFreeA (wrap t) (substA (wrap b) (wrap y) v) = 0 := by
      by_cases tb : t = b
      · subst t; exact fs
      rw [hasFreeA_substA_ne (mt wrap_inj.mp tb) (mt wrap_inj.mp yt.symm)]
      simpa [wrap_inj,tb] using tf
    have lt' : cFormDepthA v < cFormDepthA (fAllA (wrap b) v) := by
      rw [cFormDepthA_all]; exact lt_succ_self_pam _
    have smaller := rec' sub (by unfold sub; rw [cFormDepthA_substA]; exact lt')
      (adm.2.subst (wrap b) (wrap y))
    exact ⟨render sub,rec' v lt' adm.2 y yj yk fy,
      pure_congr defP jk adm.2 yb.symm fy by',
      smaller b adm.1.left adm.1.right fs,smaller t tj tk ft⟩

/-- Exchange for every admitted matrix, including ones with
nonstandard depth. Only the proof predicate must be definable. -/
theorem exchange (defP : ℒₒᵣ-predicate P) (m : w.Inc j k)
    (bx : Binder R j k x) (bi : Binder R j k i) (h : Admitted R j k φ)
    (hp : w.holds (cQ x (cQ i (render φ)))) : w.holds (cQ i (cQ x (render φ))) := by
  by_cases ix : i = x
  · subst i; exact hp
  refine commute m bx.good bi.good bx.left bx.right bi.left bi.right ix
    (freshVarA φ).raw ?_ hp
  intro d lt dj dk dx di
  have far : freshVarA φ ≤ wrap d := (wrap_lt.mpr lt).le
  have fy := hasFreeA_eq_zero_of_ge far
  have by' := hasBoundA_eq_zero_of_ge far
  have fs := hasFreeA_substA_self (mt wrap_inj.mp dx.symm) by'
  have hs := h.subst (wrap x) (wrap d)
  refine ⟨_,vacuity defP m.1 h dj dk fy,pure_congr defP m.1 h dx.symm fy by',
    vacuity defP m.1 hs bx.left bx.right fs,?_⟩
  have adm := admitted_all.mpr (And.intro bi hs)
  have unused : hasFreeA (wrap x) (fAllA (wrap i) (substA (wrap x) (wrap d) φ)) = 0 := by
    simp [fs]
  simpa only [all,wrap_raw] using vacuity defP m.1 adm bx.left bx.right unused

end Matrix

end
end OpenTuring.Calculus.GuardedHull.World
