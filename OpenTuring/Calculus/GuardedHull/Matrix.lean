module
public import OpenTuring.Calculus.GuardedHull.Restore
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

/-- Render the existing internal first-order syntax as a pure
membership matrix. Unused predicate and equality tags render as bottom.
The two incidence directions suffice to express the comparison test. -/
def algebra (M : Type) [PAStructure M] [PAModel M] : FormulaAlgebra M where
  childArg _ _ := 0
  bottom _ _ := 2
  equality _ _ := 2
  membership c _ := if fArg1A c = fArg2A c then 0 else cMA _ (fArg1A c) (fArg2A c)
  predicate _ _ := 2
  imp x y := cIA _ y x
  quantify c _ p := cIA _ (fArg1A c) p + 1
  childArg_fun _ _ := paFun_const 0
  bottom_fun _ _ := paFun_const 2
  equality_fun _ _ := paFun_const 2
  membership_fun h _ := paFun_ite (paDef_eq (paFun_fArg1A h) (paFun_fArg2A h))
    (paFun_const 0) (paFun_cMA (paFun_fArg1A h) (paFun_fArg2A h))
  predicate_fun _ _ := paFun_const 2
  imp_fun x y := paFun_cIA y x
  quantify_fun h _ p := paFun_add (paFun_cIA (paFun_fArg1A h) p) (paFun_const 1)

def render (φ : PAM V) : V := ((algebra V).toSpec.eval φ 0).raw

theorem pair_raw (a b : PAM V) : (pairC (PAM V) a b).raw = OpenTuring.Internal.cantor a.raw b.raw := by
  rw [pairC_pam_eq]
  exact raw_cantor a.raw b.raw

theorem imp_raw (a b : PAM V) : (cIA _ a b).raw = cI b.raw a.raw := by
  rw [cIA_pam_eqR, raw_add,raw_mul,raw_four,pair_raw]
  rfl

theorem mem_raw (a b : PAM V) : (cMA _ a b).raw = cM b.raw a.raw := by
  unfold cM cI
  rw [cMA_pam_eqR,raw_add,raw_mul,raw_four,pair_raw]
  change _ + ((6 : ℕ) : PAM V).raw = _
  rw [raw_nat]
  norm_num
  ring

theorem zero {φ : PAM V} (h : fTagA φ = 0) : render φ = 1 + 1 := by
  rw [render,(algebra V).eval_zero _ h]
  exact raw_two.trans one_add_one_eq_two.symm

@[simp] theorem bot : render (fBotA V) = 1 + 1 := zero fTagA_zero

@[simp] theorem eq (x y : PAM V) : render (fEqA x y) = 1 + 1 := by
  rw [render,(algebra V).eval_eq]
  exact raw_two.trans one_add_one_eq_two.symm

@[simp] theorem pred (x y : PAM V) : render (fPredA x y) = 1 + 1 := by
  rw [render,(algebra V).eval_pred]
  exact raw_two.trans one_add_one_eq_two.symm

@[simp] theorem mem (x y : PAM V) : render (fMemA x y) = nonmember x.raw y.raw := by
  rw [render,(algebra V).eval_mem]
  simp only [algebra,fArg1A_mem,fArg2A_mem,nonmember,PAM.ext_iff]
  split <;> first | rfl | exact mem_raw _ _

@[simp] theorem imp (φ ψ : PAM V) : render (fImpA φ ψ) = cI (render φ) (render ψ) := by
  rw [render,(algebra V).eval_imp]
  exact imp_raw _ _

@[simp] theorem all (x φ : PAM V) : render (fAllA x φ) = cQ x.raw (render φ) := by
  rw [render,(algebra V).eval_all]
  simp only [algebra,fArg1A_all,raw_add,imp_raw,raw_one]
  rfl

def Admitted (R : Rules P) (j k : V) (φ : PAM V) : Prop :=
  ∀ x : V, hasBoundA (wrap x) φ ≠ 0 → Binder R j k x

variable {φ ψ : PAM V}

@[simp] theorem admitted_imp : Admitted R j k (fImpA φ ψ) ↔
    Admitted R j k φ ∧ Admitted R j k ψ := by
  simp only [Admitted,hasBoundA_imp,ne_eq,bOrA_zero_iff]
  grind

@[simp] theorem admitted_all : Admitted R j k (fAllA (wrap x) φ) ↔
    Binder R j k x ∧ Admitted R j k φ := by
  simp [Admitted,wrap_inj]
  grind

theorem Admitted.subst (h : Admitted R j k φ) (x y : PAM V) :
    Admitted R j k (substA x y φ) := by
  simpa only [Admitted,hasBoundA_substA] using h

end Matrix

end
end OpenTuring.Calculus.GuardedHull.World
