module
public import I0_387.Arithmetic.Pair


/-! Cantor unpairing by internal induction on the consumed counter. The
scratch registers may initially hold any two model values. -/
@[expose] public section
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program Closed)
open I0_387Native.Physical OpenTuring.Internal OpenTuring.Arithmetic.Machine.Offset
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

structure SplitRows (p : Program Nat Nat) (entry exit src a b : Nat) where
  first : Nat
  test : Nat
  wrap : Nat
  credit : Nat
  take : p entry = some (.dec src exit first)
  incB : p first = some (.inc b test)
  testA : p test = some (.dec a wrap entry)
  detach : p wrap = some (.dec b entry credit)
  back : p credit = some (.inc a wrap)

noncomputable def unpaired (a b : Nat) (s : Store V) (n : V) : Store V :=
  OpenTuring.Store.set (OpenTuring.Store.set s a (cantorLeft n)) b (cantorRight n)

variable {nodes : List (Nat × Nat)} {p : Program Nat Nat}
variable (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
include closed

private theorem At.add_scratch {start : V} {s : Store V} {entry exit src a b : Nat}
    (rows : SplitRows p entry exit src a b) (ab : a ≠ b)
    (h : At nodes start rows.first s) :
    At nodes start entry (unpaired a b s (cantor (s a) (s b)+1)) := by
  let increased := OpenTuring.Store.set s b (s b+1)
  have bump : At nodes start rows.test increased := h.increment closed rows.incB
  have first : increased a = s a := write_other _ ab _
  by_cases zero : s a = 0
  · let shifted := OpenTuring.Store.set (OpenTuring.Store.set increased b 0) a (increased a+increased b)
    have ready := bump.decrement_zero closed rows.testA (first.trans zero)
    have done : At nodes start entry shifted := ready.transfer closed rows.detach rows.back ab.symm
    have value : cantor (s a) (s b)+1 = cantor (s b+1) 0 := by rw [zero,cantor_wrap]
    have correct : shifted = unpaired a b s (cantor (s b+1) 0) := by
      funext i
      by_cases one : i = a <;> by_cases two : i = b <;>
        simp_all [shifted,increased,OpenTuring.Store.set,unpaired]
    rw [value,←correct]
    exact done
  · obtain ⟨left,positive⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr zero)
    have done := bump.decrement_positive closed rows.testA (first.trans positive)
    have value : cantor (s a) (s b)+1 = cantor left (s b+1) := by rw [positive,cantor_next]
    have correct : OpenTuring.Store.set increased a left = unpaired a b s (cantor left (s b+1)) := by
      funext i
      by_cases one : i = a <;> by_cases two : i = b <;>
        simp_all [increased,OpenTuring.Store.set,unpaired]
    rw [value,←correct]
    exact done

theorem At.split {start : V} {s : Store V} {entry exit src a b : Nat}
    (h : At nodes start entry s) (rows : SplitRows p entry exit src a b)
    (sa : src ≠ a) (sb : src ≠ b) (ab : a ≠ b) :
    At nodes start exit (unpaired a b (OpenTuring.Store.set s src 0) (cantor (s a) (s b)+s src)) := by
  let code := cantor (s a) (s b)
  let states (j : V) := unpaired a b (OpenTuring.Store.set s src (s src-j)) (code+j)
  have initial : states 0 = s := by
    funext i
    by_cases one : i = a <;> by_cases two : i = b <;> by_cases source : i = src <;>
      simp_all [states,code,OpenTuring.Store.set,unpaired]
  have graphs (i : Nat) : 𝚺ᴬ₁-Function₁[V] (fun j => states j i) := by
    by_cases one : i = a <;> by_cases two : i = b <;> by_cases source : i = src <;>
      simp only [states,unpaired,OpenTuring.Store.set,one,two,source,ite_true,ite_false] <;> definability
  have source (j : V) : states j src = s src-j := by simp [states,unpaired,OpenTuring.Store.set,sa,sb]
  have round (j : V) (earlier : j < s src) (here : At nodes start entry (states j)) :
      At nodes start entry (states (j+1)) := by
    let current := OpenTuring.Store.set (states j) src (s src-(j+1))
    have positive : states j src = (s src-(j+1))+1 := by
      simpa only [source,zero_add,add_zero] using (sub_succ_add_succ earlier (0 : V)).symm
    have spend : At nodes start rows.first current := here.decrement_positive closed rows.take positive
    have first : current a = cantorLeft (code+j) := by simp [current,states,unpaired,OpenTuring.Store.set,sa.symm,ab]
    have second : current b = cantorRight (code+j) := by simp [current,states,unpaired,OpenTuring.Store.set,sb.symm]
    have pair : cantor (current a) (current b) = code+j := by
      rw [first,second]
      exact cantor_encode_decode _
    have endCycle := spend.add_scratch closed rows ab
    rw [pair,add_assoc] at endCycle
    have updated : unpaired a b current (code+(j+1)) = states (j+1) := by
      funext i
      by_cases one : i = a <;> by_cases two : i = b <;> by_cases selected : i = src <;>
        simp_all [current,states,unpaired,OpenTuring.Store.set]
    exact updated ▸ endCycle
  have finished := At.repeat_at (limit := s src) states graphs (initial.symm ▸ h) round _ (le_refl _)
  have zero : states (s src) src = 0 := by rw [source,Arithmetic.sub_self]
  simpa only [states,Arithmetic.sub_self,code] using finished.decrement_zero closed rows.take zero

end I0_387Native.Program
