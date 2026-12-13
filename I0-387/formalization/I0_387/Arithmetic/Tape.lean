module
public import OpenTuring.Arithmetic.Offset.Reach
public import OpenTuring.Arithmetic.Offset.StandardReplay
public import I0_387.Startup
public import I0_387.Physical

/-! Lift the exact 387-state table and its bounded decoder windows to the
generic arithmetic trace. Tape contents and trace lengths are elements of
the arithmetic model. -/
@[expose] public section
namespace I0_387Native
open OpenTuring.Machine.Offset OpenTuring.Arithmetic.Machine.Offset I0_387.Physical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

private theorem depart_window {w v : Window} (h : depart w = some v) :
    ∃ n, 0 < n ∧ OpenTuring.PartialRun.advance (Window.step I0_387.offsetMachine) w n = some v := by
  obtain ⟨y,e,h⟩ := Option.bind_eq_some_iff.mp (show (w.step I0_387.offsetMachine).bind (walk 200) = some v by
    simpa only [depart,Window.stepFast_eq] using h)
  obtain ⟨n,_,t⟩ := Window.runUntil_sound (table := I0_387.offsetMachine) (stopState := fun q => q == 202 || q == 387) h
  exact ⟨n+1,Nat.zero_lt_succ _,by rw [OpenTuring.PartialRun.advance,e]; exact t⟩

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem walk_model {fuel : Nat} {w v : Window} (h : walk fuel w = some v) (l r : V) :
    ModelReaches I0_387.offsetMachine (modelWindow w l r) (modelWindow v l r) := by
  obtain ⟨_,_,ran⟩ := Window.runUntil_sound (table := I0_387.offsetMachine) (stopState := fun q => q == 202 || q == 387) h
  exact .window ran l r

theorem depart_model {w v : Window} (h : depart w = some v) (l r : V) :
    ∃ n : V, 0 < n ∧ trace I0_387.offsetMachine n (modelWindow w l r) = modelWindow v l r := by
  obtain ⟨n,pos,ran⟩ := depart_window h
  exact ⟨n,by simpa using (Nat.cast_lt.mpr pos : (0 : V) < (n : V)),model_window_run ran l r⟩

theorem startup_model :
    atTime I0_387.offsetMachine (15152 : V) = modelConfig 202 (2 : V) 0x7f5fdaab9fffffffffffffd3 :=
  replay_of_run (table := I0_387.offsetMachine) I0_387.startup

theorem halting_after_startup :
    (haltsDef I0_387.offsetMachine).val.Evalb (![] : Fin 0 → V) ↔
      ∃ n : V, Terminal I0_387.offsetMachine
        (trace I0_387.offsetMachine n (modelConfig 202 (2 : V) 0x7f5fdaab9fffffffffffffd3)) := by
  simpa only [trace_from_blank,startup_model] using halts_after_prefix I0_387.offsetMachine (15152 : V)

theorem terminal_387 (l r : V) : Terminal I0_387.offsetMachine (modelConfig 387 l r) := by
  obtain ⟨read,_,digit⟩ := modelDigit_has_literal_read I0_387.offsetMachine 387 r
  have empty : OpenTuring.Machine.Offset.row I0_387.offsetMachine 387 read = 0 := by cases read <;> decide +kernel
  simpa [Terminal,modelConfig,empty] using digit

end I0_387Native
