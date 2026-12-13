module
public import OpenTuring.Calculus.GuardedHull.Support
public import OpenTuring.Calculus.GuardedHull.Marker
public import OpenTuring.Calculus.CGB2.Fold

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

/-- Reserve three signs and a comparison test, then use fresh
tautologies as the names of the source variables. -/
def site (x : V) := tag (x+4)

theorem site_injective : Function.Injective (site (V := V)) :=
  fun _ _ e => add_right_cancel (tag_injective e)

theorem apart {z : V} (x : V) (lt : z < 4) : site x ≠ tag z :=
  fun e => (lt_of_lt_of_le lt (by simp : (4 : V) ≤ x+4)).ne' (tag_injective e)

theorem binder (R : Rules P) (x : V) : Binder R (tag 0) (tag 1) (site x) :=
  ⟨tag_good R _,apart _ (by simp),apart _ (by simp)⟩

theorem reserved (R : Rules P) {n : V} (h : 1 < n) :
    Binder R (tag 0) (tag 1) (tag n) :=
  ⟨tag_good R _,mt (fun e => tag_injective e) (lt_trans zero_lt_one h).ne',mt (fun e => tag_injective e) h.ne'⟩

section
variable {l : Nat} {f g : (Fin l → PAM V) → PAM V}

theorem imp_fun (hf : PAFunN l f) (hg : PAFunN l g) :
    PAFunN l (fun u => wrap (cI (f u).raw (g u).raw)) :=
  paFunN_congr (fun _ => PAM.ext (imp_raw _ _)) (paFun_cIA hg hf)

theorem all_fun (hf : PAFunN l f) (hg : PAFunN l g) :
    PAFunN l (fun u => wrap (cQ (f u).raw (g u).raw)) :=
  paFunN_congr (fun _ => PAM.ext (by rw [raw_add,raw_one]; rfl))
    (paFun_add (imp_fun hg hf) (paFun_const 1))

theorem mem_fun (hf : PAFunN l f) (hg : PAFunN l g) :
    PAFunN l (fun u => wrap (cM (f u).raw (g u).raw)) :=
  paFunN_congr (fun _ => PAM.ext (mem_raw _ _)) (paFun_cMA hg hf)

theorem tag_fun (hf : PAFunN l f) : PAFunN l (fun u => wrap (tag (f u).raw)) :=
  let h := all_fun hf (paFun_const 0)
  imp_fun h h

theorem site_fun (hf : PAFunN l f) : PAFunN l (fun u => wrap (site (f u).raw)) :=
  paFunN_congr (fun _ => by rw [raw_add,raw_four]; rfl) (tag_fun (paFun_add hf (paFun_const 4)))

theorem nonmember_fun (hf : PAFunN l f) (hg : PAFunN l g) :
    PAFunN l (fun u => wrap (nonmember (f u).raw (g u).raw)) := by
  refine paFunN_congr ?_ (paFun_ite (paDef_eq hf hg) (paFun_const 0) (mem_fun hg hf))
  intro u
  simp only [nonmember,PAM.ext_iff]
  split <;> rfl

theorem neg_fun (hf : PAFunN l f) : PAFunN l (fun u => wrap (notCode (f u).raw)) :=
  imp_fun hf (paFun_const (wrap (1+1)))

theorem both_fun (hf : PAFunN l f) (hg : PAFunN l g) :
    PAFunN l (fun u => wrap (both (f u).raw (g u).raw)) :=
  neg_fun (imp_fun hf (neg_fun hg))

theorem same_fun (hf : PAFunN l f) (hg : PAFunN l g) :
    PAFunN l (fun u => wrap (same (f u).raw (g u).raw)) :=
  both_fun (imp_fun hf hg) (imp_fun hg hf)

theorem neq_fun (i : V) (hf : PAFunN l f) (hg : PAFunN l g) :
    PAFunN l (fun u => wrap (inequality i (f u).raw (g u).raw)) :=
  let t := paFun_const (k := l) (wrap i)
  neg_fun (all_fun t (both_fun (same_fun (mem_fun hf t) (mem_fun hg t))
    (same_fun (mem_fun t hf) (mem_fun t hg))))
end

def encoding (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] : CGB2.Fold V where
  name x _ := wrap (site x.raw)
  atom x := if x = 0 then 0 else wrap (1+1)
  imp p q := wrap (cI p.raw q.raw)
  all x p := wrap (cQ x.raw p.raw)
  mem x y := wrap (nonmember x.raw y.raw)
  neq x y := wrap (inequality (tag 3) x.raw y.raw)
  name_fun x _ := site_fun x
  atom_fun h := paFun_ite (paDef_eq h (paFun_const 0)) (paFun_const 0) (paFun_const _)
  imp_fun := imp_fun
  all_fun := all_fun
  mem_fun := nonmember_fun
  neq_fun := neq_fun _

def translate (p : PAM V) := ((encoding V).formula p).raw

theorem atom {p : PAM V} (h : p < 4) : translate p = if p = 0 then 0 else 1+1 := by
  rw [translate,(encoding V).formula_atom h]
  simp only [encoding]
  split <;> rfl

@[simp] theorem imp (x y : PAM V) :
    translate (cIA _ x y) = cI (translate x) (translate y) := by
  rw [translate,(encoding V).formula_cIA]; rfl
@[simp] theorem all (x y : PAM V) :
    translate (cQA _ x y) = cQ (site x.raw) (translate y) := by
  rw [translate,(encoding V).formula_cQA]; rfl
@[simp] theorem mem (x y : PAM V) :
    translate (cMA _ x y) = nonmember (site x.raw) (site y.raw) := by
  rw [translate,(encoding V).formula_cMA]; rfl
@[simp] theorem ne (x y : PAM V) :
    translate (cEA _ x y) = inequality (tag 3) (site x.raw) (site y.raw) := by
  rw [translate,(encoding V).formula_cEA]; rfl

@[simp] theorem falsum : translate (cFA (PAM V)) = 1+1 := by
  rw [cFA_pam_eqR,atom (by simpa using natCast_lt_iff (M := V).mpr (by decide : 2 < 4))]
  exact ite_eq_right (by simpa using (natCast_inj_pam (M := V)).not.mpr (by decide : (2:ℕ) ≠ 0))

theorem zero : translate (zeroA (PAM V)) = 0 := by
  change translate (ofNatA (PAM V) 0) = _
  rw [ofNatA_pam,Nat.cast_zero,atom (by simpa using natCast_lt_iff (M := V).mpr (by decide : 0 < 4)),ite_eq_left rfl]

theorem one : translate (ofNatA (PAM V) 1) = 1+1 := by
  rw [ofNatA_pam,Nat.cast_one,atom (by simpa using natCast_lt_iff (M := V).mpr (by decide : 1 < 4)),ite_eq_right one_ne_zero_pam]

end Embedding

end
end OpenTuring.Calculus.GuardedHull.World
