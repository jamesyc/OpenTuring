module
public import OpenTuring.Calculus.GuardedHull.Comparison
public import OpenTuring.Encoding.Pairing.ModelDecode

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.World
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop} {R : Rules P}
noncomputable section
variable {w v : World R} {i j k x y z a b c d : V}

def marker (a b n : V) := both (notCode (cM a b)) (cM a n)

variable {n : V}

theorem marker_iff (ab : a ≠ b) (an : a ≠ n) :
    w.holds (marker a b n) ↔ w.Inc a b ∧ ¬ w.Inc a n := by
  simp [marker,Inc,ab,an]

theorem Step.marker_forward (s : w.Step i v) (gi : Good R i)
    (ab : a ≠ b) (an : a ≠ n) (ia : i ≠ a) (ib : i ≠ b) (h : i ≠ n)
    (m : w.holds (marker a b n)) : v.holds (marker a b n) := by
  rwa [marker_iff ab an,s.fixed (gi w) (gi v) ia ib,s.fixed (gi w) (gi v) ia h,
    ← marker_iff ab an]

/-- The first mark comes from a false label and the common witness,
before making any use of the marked copy rule. -/
theorem joint (w : World R) (gb : Good R b) (gn : Good R n)
    (ab : a ≠ b) (an : a ≠ n) (bn : b ≠ n) :
    ∃ v : World R, v.holds (marker a b n) := by
  obtain ⟨c,hc,ec⟩ := fresh R (1+1) [a,b]
  simp at hc
  obtain ⟨v,z,_,vz,_,h⟩ := w.gate_path hc.1 hc.1
  obtain ⟨s,_,_,m⟩ := h.take hc.1 vz.symm (fun q => v.bot ((ec v).mp q))
  obtain ⟨t,st,e⟩ := m.copy c b
  have mt := e.right (st.keep (gb s) m ab.symm (Ne.symm hc.2)).2 ab.symm
  obtain ⟨o,u,r,l,_,h'⟩ := t.gate_path an.symm an.symm
  refine ⟨o,(marker_iff ab an).mpr ⟨(r.keep (gn t) mt an.symm bn.symm).2,?_⟩⟩
  intro bad
  obtain ⟨z',_,no,_⟩ := h'.closed o l.symm bad
  exact no (gn z')

def tag (i : V) := cI (cQ i 0) (cQ i 0)

theorem tag_good (R : Rules P) (i : V) : Good R (tag i) :=
  fun w => w.thm (R.identity _)

private theorem imp_args_eq {p q r s : V} (h : cI p q = cI r s) : q = s ∧ p = r := by
  unfold cI at h
  exact OpenTuring.Internal.cantor_injective (mul_left_cancel₀ (by simp : (4 : V) ≠ 0) (add_right_cancel h))

theorem tag_injective : Function.Injective (tag (V := V)) := by
  intro x y h
  exact (imp_args_eq (add_right_cancel (imp_args_eq h).1)).1

end
end OpenTuring.Calculus.GuardedHull.World
