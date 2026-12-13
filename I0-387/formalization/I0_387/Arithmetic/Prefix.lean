module
public import I0_387.Arithmetic.Control
public import I0_387.SourceBoot


@[expose] public section

/-! Lift any checked standard finite register prefix into an arbitrary
arithmetic model. Subsequent register execution remains model-internal. -/
namespace I0_387Native.Program
open I0_387
open OpenTuring.RegisterMachine.Observable (Program)
open I0_387Native.Physical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def readStandard (v : List Nat) : Store V :=
  fun i => (SourceBoot.read v i : V)

private theorem readStandard_set {v : List Nat} {r : Nat} (h : r < v.length) (k : Nat) :
    readStandard (V := V) (v.set r k) = OpenTuring.Store.set (readStandard v) r (k : V) := by
  funext j
  by_cases same : r = j
  · subst j
    simp [readStandard,SourceBoot.read,OpenTuring.Store.set,List.getD_eq_getElem?_getD,h]
  · simp [readStandard,SourceBoot.read,OpenTuring.Store.set,List.getD_eq_getElem?_getD,same,Ne.symm same]

attribute [local irreducible] At AtPhysical Physical.fullFrame

private theorem At.standard_tick {p : Program Nat Nat} {nodes start} {c d : SourceBoot.State}
    (closed : StepClosed p physicalStep (fun n => n ∈ nodes))
    (here : At nodes start c.1 (readStandard (V := V) c.2))
    (run : SourceBoot.tick p c = some d) : At nodes start d.1 (readStandard d.2) := by
  obtain ⟨pc,regs⟩ := c
  cases row : p pc with
  | none => simp [SourceBoot.tick,row] at run
  | some op =>
    cases op with
    | halt => simp [SourceBoot.tick,row] at run
    | inc r next =>
      by_cases fits : r < regs.length <;> simp [SourceBoot.tick,row,fits] at run
      subst d
      have moved := here.increment closed row
      rw [readStandard_set fits]
      simpa only [readStandard,Nat.cast_add,Nat.cast_one] using moved
    | dec r no positive =>
      by_cases fits : r < regs.length <;> simp [SourceBoot.tick,row,fits] at run
      cases value : SourceBoot.read regs r with
      | zero =>
        have state : d = (no,regs) := by simpa [value] using run.symm
        rw [state]
        change At nodes start no (readStandard regs)
        exact here.decrement_zero closed row (by simp [readStandard,value])
      | succ n =>
        have state : d = (positive,regs.set r n) := by simpa [value] using run.symm
        rw [state]
        change At nodes start positive (readStandard (regs.set r n))
        rw [readStandard_set fits]
        exact here.decrement_positive closed row (by simp [readStandard,value,Nat.cast_succ])

theorem At.standard_prefix {p : Program Nat Nat} {nodes start} {c d : SourceBoot.State} {n : Nat}
    (closed : StepClosed p physicalStep (fun n => n ∈ nodes))
    (here : At nodes start c.1 (readStandard (V := V) c.2))
    (run : SourceBoot.execute p n c = some d) : At nodes start d.1 (readStandard d.2) := by
  induction n generalizing c with
  | zero => exact Option.some.inj run ▸ here
  | succ n ih =>
    obtain ⟨middle,step,last⟩ := Option.bind_eq_some_iff.mp run
    exact ih (here.standard_tick closed step) last

end I0_387Native.Program
