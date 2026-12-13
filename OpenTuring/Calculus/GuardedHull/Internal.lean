module
public import OpenTuring.Calculus.GuardedHull.Matrix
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

/-- The quantification over worlds disappears before applying induction
in the arithmetic model. Only the proof predicate P occurs in the tests. -/
def guard (j k g p : V) := cI (notCode (cM j k)) (cI g p)
def stableCode (i p : V) := both (cI p (cQ i p)) (cI (notCode p) (cQ i (notCode p)))

variable {p q g : V}

theorem guard_iff (R : Rules P) (jk : j ≠ k) :
    P (guard j k g p) ↔ ∀ w : World R, w.Inc j k → w.holds g → w.holds p := by
  rw [← valid_iff R]
  simp [guard,World.imp,Inc,jk]

theorem fixed_iff (jk : j ≠ k) :
    Fixed R j k i p ↔ P (guard j k i (stableCode i p)) := by
  rw [guard_iff R jk]
  simp only [stableCode,and_iff,World.imp,neg,box]
  constructor
  · intro h w m wi
    exact ⟨fun hp v s => (h m s wi).mp hp,fun hn v s => mt (h m s wi).mpr hn⟩
  intro h w v m s wi
  exact ⟨fun hp => (h w m wi).1 hp v s,fun hv => by_contra fun hn => (h w m wi).2 hn v s hv⟩

theorem variant_iff (jk : j ≠ k) :
    Variant R j k x d p q ↔ ∀ g,
      (∀ t, t ≠ x → t ≠ d → P (guard j k g (comparison x d t))) →
      P (guard j k g (same p q)) := by
  simp only [guard_iff R jk,same,World.imp,and_iff]
  constructor
  · intro e g f w m h
    have mirrors : w.Mirrors j k x d :=
      ⟨g,h,fun u mu ug t tx td => (comparison_iff tx.symm td.symm).mp (f t tx td u mu ug)⟩
    exact ⟨(e m mirrors).mp,(e m mirrors).mpr⟩
  intro h w m e
  obtain ⟨g,hg,f⟩ := e
  have a := h g (fun t tx td u mu ug =>
    (comparison_iff tx.symm td.symm).mpr (f u mu ug t tx td)) w m hg
  exact ⟨a.1,a.2⟩

def depth (z : V) := (cFormDepthA (wrap z)).raw
def bound (x z : V) := (hasBoundA (wrap x) (wrap z)).raw
def free (x z : V) := (hasFreeA (wrap x) (wrap z)).raw
def output (z : V) := render (wrap z)
def renamed (x d z : V) := (substA (wrap x) (wrap d) (wrap z)).raw

scoped instance depth_def : ℒₒᵣ-function₁ (depth (V := V)) :=
  function_raw (paFun_cFormDepthA (paFun_proj 0)).toFinite
scoped instance bound_def : ℒₒᵣ-function₂ (bound (V := V)) :=
  function_raw (paFun_hasBoundA (paFun_proj 0) (paFun_proj 1)).toFinite
scoped instance free_def : ℒₒᵣ-function₂ (free (V := V)) :=
  function_raw (paFun_hasFreeA (paFun_proj 0) (paFun_proj 1)).toFinite
scoped instance output_def : ℒₒᵣ-function₁ (output (V := V)) :=
  function_raw ((algebra V).toSpec.paFun_app (paFun_proj 0) (paFun_const 0)).toFinite
scoped instance renamed_def : ℒₒᵣ-function₃ (renamed (V := V)) :=
  function_raw (paFun_substA (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)).toFinite

scoped instance imp_def : ℒₒᵣ-function₂ (cI (V := V)) := by
  have e : cI (V := V) = fun a b => (cIA _ (wrap b) (wrap a)).raw :=
    funext fun a => funext fun b => (imp_raw _ _).symm
  rw [e]
  exact function_raw (paFun_cIA (paFun_proj 1) (paFun_proj 0)).toFinite

theorem adm_iff (z : V) : Admitted R j k (wrap z) ↔
    ∀ x, bound x z ≠ 0 → P x ∧ x ≠ j ∧ x ≠ k := by
  simp only [Admitted,bound,ne_eq,← raw_zero (V := V),← PAM.ext_iff,← valid_iff R]
  exact forall_congr' fun x => imp_congr_right fun _ =>
    ⟨fun b => ⟨b.good,b.left,b.right⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

scoped instance same_def : ℒₒᵣ-function₂ (same (V := V)) := by
  unfold same both notCode
  definability
scoped instance mem_def : ℒₒᵣ-function₂ (cM (V := V)) := by
  unfold cM
  definability
scoped instance comparison_def : ℒₒᵣ-function₃ (comparison (V := V)) := by
  unfold comparison both notCode
  definability
scoped instance guard_def (j k : V) : ℒₒᵣ-function₂ (guard j k) := by
  unfold guard
  definability
scoped instance stable_def : ℒₒᵣ-function₂ (stableCode (V := V)) := by
  unfold stableCode both notCode cQ
  definability

set_option maxHeartbeats 450000 in
theorem variant_defined (defP : ℒₒᵣ-predicate P) (jk : j ≠ k) :
    ℒₒᵣ-predicate (fun z : V => Admitted R j k (wrap z) →
      ∀ x d, x ≠ d → hasFreeA (wrap d) (wrap z) = 0 → hasBoundA (wrap d) (wrap z) = 0 →
        Variant R j k x d (output z) (output (renamed x d z))) := by
  let := defP
  have e (x z : V) : hasFreeA (wrap x) (wrap z) = 0 ↔ free x z = 0 := PAM.ext_iff
  have f (x z : V) : hasBoundA (wrap x) (wrap z) = 0 ↔ bound x z = 0 := PAM.ext_iff
  simp only [variant_iff jk,adm_iff,e,f]
  definability

theorem fixed_defined (defP : ℒₒᵣ-predicate P) (jk : j ≠ k) :
    ℒₒᵣ-predicate (fun n : V => ∀ z : V, depth z = n → Admitted R j k (wrap z) →
      ∀ i, i ≠ j → i ≠ k → hasFreeA (wrap i) (wrap z) = 0 →
        Fixed R j k i (output z)) := by
  let := defP
  have e (x z : V) : hasFreeA (wrap x) (wrap z) = 0 ↔ free x z = 0 := PAM.ext_iff
  simp only [fixed_iff jk,adm_iff,e]
  definability

end Matrix

end
end OpenTuring.Calculus.GuardedHull.World
