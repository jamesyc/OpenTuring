module
public import I0_387.Arithmetic.Equality
public import I0_387.Arithmetic.Stack
public import I0_387.SourceControl


@[expose] public section

/-! AX's two freshness guards consume the three parameter counters and
retain the constructed bundle exactly when its binder is distinct. -/
namespace I0_387Native.Program
open I0_387
open I0_387Native.Physical
open I0_387.SourceControl (sourceStep)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
attribute [local irreducible] Seen At sourceStep

private def address (xs : List Nat) (i : Nat) := xs[i]?.getD 0
private def clearSite (site : Nat → Nat) (i : Nat) := if i = 0 then site 6 else site 7
private noncomputable def guardedFields (s : Store V) :=
  if s 5 = s 6 then OpenTuring.Store.set (equalityClear 5 6 s) 1 0 else equalityClear 5 6 s

private theorem Seen.discard {nodes site start s}
    (here : Seen sourceStep nodes start (site 0) (s : Store V))
    (closed : StepClosed sourceStep physicalStep (fun n => n ∈ nodes))
    (compare : Observes (equalityCode 5 6) sourceStep site 8)
    (erase : Observes (drainCode 1) sourceStep (clearSite site) 2) :
    Seen sourceStep nodes start (site 7) (guardedFields s) := by
  have compared := here.equality closed compare (by decide)
  by_cases equal : s 5 = s 6
  · rw [ite_eq_left equal] at compared
    have ready : Seen sourceStep nodes start ((clearSite site) 0) (equalityClear 5 6 s) := compared
    simpa only [clearSite,show (1 : Nat) ≠ 0 by decide,ite_false,guardedFields,ite_eq_left equal] using
      ready.erase closed erase
  · simpa only [guardedFields,ite_eq_right equal] using compared

private def firstGate := address [45239264,180957060,180957062,180957063,45239266,180957068,11309817,11309818]
private def secondGate := address [45239288,180957156,180957158,180957159,45239290,180957164,11309823,16]

set_option maxRecDepth 10000 in
private theorem first_rows : Observes (equalityCode 5 6) sourceStep firstGate 8 ∧
    Observes (drainCode 1) sourceStep (clearSite firstGate) 2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem second_rows : Observes (equalityCode 5 6) sourceStep secondGate 8 ∧
    Observes (drainCode 1) sourceStep (clearSite secondGate) 2 := by decide +kernel

set_option maxRecDepth 10000 in
theorem Seen.ax_finish {nodes : List (Nat × Nat)} {begin : V} (base : Store V) (top stack a b c : V)
    (here : Seen sourceStep nodes begin 2827452 (bank base top stack a b c))
    (closed : StepClosed sourceStep physicalStep (fun n => n ∈ nodes)) :
    Seen sourceStep nodes begin 16 (bank base (if c = a ∨ c = b then 0 else top) stack 0 0 0) := by
  let s := bank base top stack a b c
  let copied := OpenTuring.Store.set (OpenTuring.Store.set (OpenTuring.Store.set s 3 0) 6 (s 6+s 3)) 7 (s 7+s 3)
  have copy : Seen sourceStep nodes begin (firstGate 0) copied :=
    here.copy closed (site := address [2827452,5654906,5654907,45239264])
      (by decide +kernel) (by decide) (by decide) (by decide)
  have tested := copy.discard closed first_rows.1 first_rows.2
  let t := guardedFields copied
  let moved := OpenTuring.Store.set (OpenTuring.Store.set t 7 0) 6 (t 6+t 7)
  have move : Seen sourceStep nodes begin 11309820 moved :=
    tested.move closed (site := address [11309818,11309819,11309820]) (by decide +kernel) (by decide)
  let shifted := OpenTuring.Store.set (OpenTuring.Store.set moved 4 0) 5 (moved 5+moved 4)
  have shift : Seen sourceStep nodes begin (secondGate 0) shifted :=
    move.move closed (site := address [11309820,11309821,45239288]) (by decide +kernel) (by decide)
  have done := shift.discard closed second_rows.1 second_rows.2
  have output : guardedFields shifted = bank base (if c = a ∨ c = b then 0 else top) stack 0 0 0 := by
    funext i
    by_cases first : b = c <;> by_cases second : a = c <;>
      rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [guardedFields,shifted,moved,t,copied,s,equalityClear,OpenTuring.Store.set,bank,first,second,eq_comm]
  exact output ▸ done

end I0_387Native.Program
