module
public import I0_387.Arithmetic.Observed


/-! The destructive equality gate compares arbitrary counters in an
arithmetic model. Its induction runs to the smaller model-valued counter. -/
@[expose] public section
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program)
open I0_387Native.Physical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def equalityCode (x y : Nat) : Program Nat Nat
  | 0 => some (.dec x 4 1)
  | 1 => some (.dec y 2 0)
  | 2 => some (.inc y 3)
  | 3 => some (.dec x 4 3)
  | 4 => some (.dec y 6 5)
  | 5 => some (.dec y 7 5)
  | _ => none

def equalityClear (x y : Nat) (s : Store V) := OpenTuring.Store.set (OpenTuring.Store.set s x 0) y 0

set_option maxHeartbeats 400000 in
theorem At.equality {nodes x y start s}
    (here : At nodes start 0 (s : Store V))
    (closed : StepClosed (equalityCode x y) I0_387.physicalStep (fun n => n ∈ nodes))
    (distinct : x ≠ y) :
    At nodes start (if s x = s y then 6 else 7) (equalityClear x y s) := by
  let states (n : V) := OpenTuring.Store.set (OpenTuring.Store.set s x (s x-n)) y (s y-n)
  have initial : states 0 = s := by simp [states,write_read]
  have graphs (i : Nat) : 𝚺ᴬ₁-Function₁[V] (fun n => states n i) := by
    by_cases hx : i = x <;> by_cases hy : i = y <;>
      simp only [states,OpenTuring.Store.set,hx,hy,ite_true,ite_false] <;> definability
  have step (n : V) (earlier : n < min (s x) (s y)) (atN : At nodes start 0 (states n)) :
      At nodes start 0 (states (n+1)) := by
    let spent := OpenTuring.Store.set (states n) x (s x-(n+1))
    have xpos : states n x = (s x-(n+1))+1 := by
      simpa [states,OpenTuring.Store.set,distinct] using
        (sub_succ_add_succ (lt_of_lt_of_le earlier (min_le_left _ _)) (0 : V)).symm
    have ypos : spent y = (s y-(n+1))+1 := by
      simpa [spent,states,OpenTuring.Store.set,distinct.symm] using
        (sub_succ_add_succ (lt_of_lt_of_le earlier (min_le_right _ _)) (0 : V)).symm
    have first : At nodes start 1 spent := atN.decrement_positive closed rfl xpos
    have second := first.decrement_positive closed (by rfl) ypos
    have exactState : OpenTuring.Store.set spent y (s y-(n+1)) = states (n+1) := by
      funext i
      by_cases hx : i = x <;> by_cases hy : i = y <;> simp_all [spent,states,OpenTuring.Store.set]
    exact exactState ▸ second
  have atLimit := At.repeat_at states graphs (initial.symm ▸ here) step _ (le_refl _)
  have cleared (n : V) : equalityClear x y (states n) = equalityClear x y s := by
    funext i
    by_cases hx : i = x <;> by_cases hy : i = y <;> simp_all [equalityClear,states,OpenTuring.Store.set]
  have finish (t : Store V) (atGuard : At nodes start 4 t) (xzero : t x = 0) :
      At nodes start (if t y = 0 then 6 else 7) (equalityClear x y t) := by
    have left : OpenTuring.Store.set t x 0 = t := by simpa only [xzero] using write_read t x
    by_cases yzero : t y = 0
    · have out := atGuard.decrement_zero closed (by rfl) yzero
      have clean : equalityClear x y t = t := by
        unfold equalityClear
        rw [left]
        simpa only [yzero] using write_read t y
      simpa only [yzero,ite_true,clean] using out
    · obtain ⟨n,positive⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr yzero)
      have spent : At nodes start 5 (OpenTuring.Store.set t y n) := atGuard.decrement_positive closed rfl positive
      have out := spent.drain closed (by rfl)
      simpa only [equalityClear,left,write_overwrite,ite_eq_right yzero] using out
  by_cases order : s x ≤ s y
  · rw [min_eq_left order] at atLimit
    have xzero : states (s x) x = 0 := by simp [states,OpenTuring.Store.set,distinct]
    have moved : At nodes start 4 (states (s x)) := atLimit.decrement_zero closed rfl xzero
    have equality : states (s x) y = 0 ↔ s x = s y := by
      simp only [states,write_at,sub_eq_zero_iff_le]
      exact ⟨fun le => le_antisymm order le,fun same => same ▸ le_refl _⟩
    simpa only [cleared,equality] using finish _ moved xzero
  · have less : s y < s x := lt_of_not_ge order
    rw [min_eq_right (le_of_lt less)] at atLimit
    let t := states (s y)
    have xpos : 0 < t x := by
      change 0 < (states (s y)) x
      simp only [states,OpenTuring.Store.set,distinct,ite_false,ite_true]
      exact pos_iff_ne_zero.mpr (fun eq => order (sub_eq_zero_iff_le.mp eq))
    have yzero : t y = 0 := by simp [t,states,write_at]
    obtain ⟨n,positive⟩ := eq_succ_of_pos xpos
    let spent := OpenTuring.Store.set t x n
    have spentY : spent y = 0 := by simp [spent,distinct.symm,yzero]
    have first : At nodes start 1 spent := atLimit.decrement_positive closed rfl positive
    have marked := first.decrement_zero closed (by rfl) spentY
    let flagged := OpenTuring.Store.set spent y (spent y+1)
    let final := OpenTuring.Store.set flagged x 0
    have flagAt : At nodes start 3 flagged := marked.increment closed rfl
    have finalAt : At nodes start 4 final := flagAt.drain closed rfl
    have xzero : final x = 0 := by simp [final,write_at]
    have ypositive : final y ≠ 0 := by simp [final,flagged,OpenTuring.Store.set,distinct.symm,spentY]
    have same : equalityClear x y final = equalityClear x y s := by
      rw [←cleared (s y)]
      funext i
      by_cases hx : i = x <;> by_cases hy : i = y <;>
        simp_all [equalityClear,final,flagged,spent,t,OpenTuring.Store.set]
    simpa only [ite_eq_right ypositive,ite_eq_right (ne_of_gt less),same] using finish final finalAt xzero

theorem Seen.equality {p nodes site x y start s}
    (here : Seen p nodes start (site 0) (s : Store V))
    (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
    (rows : Observes (equalityCode x y) p site 8) (distinct : x ≠ y) :
    Seen p nodes start (if s x = s y then site 6 else site 7) (equalityClear x y s) := by
  have localHere := at_observation.mpr (And.intro (by decide : 0 < 8) here)
  have done := localHere.equality (observation_closed rows closed) distinct
  have result := (at_observation.mp done).2
  simpa only [apply_ite] using result

end I0_387Native.Program
