module
public import I0_387.Arithmetic.At


@[expose] public section
namespace I0_387Native.Program
open OpenTuring.Machine.Offset OpenTuring.Arithmetic.Machine.Offset I0_387Native.Physical
open OpenTuring.RegisterMachine.Observable (Program Closed successors)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem AtPhysical.move {start : V} {a b op s t}
    (here : AtPhysical start a s) (row : I0_387.physicalStep a = some op)
    (next : nextState op s = some (b,t)) : AtPhysical start b t := by
  obtain ⟨gap,left,n,ran⟩ := here
  have effect := implements row (s := s) (c := fullFrame a gap left (layout s)) ⟨gap,left,rfl⟩
  simp only [DecodedAction,next] at effect
  obtain ⟨m,d,_,step,gap',left',eq⟩ := effect
  exact ⟨gap',left',n+m,by rw [trace_add,ran,step,eq]⟩

private theorem AtPhysical.stop {start : V} {a s}
    (here : AtPhysical start a s) (row : I0_387.physicalStep a = some .halt) : Stops start := by
  obtain ⟨gap,left,n,ran⟩ := here
  obtain ⟨m,halted⟩ := implements row (s := s) (c := fullFrame a gap left (layout s)) ⟨gap,left,rfl⟩
  exact ⟨n+m,by rwa [trace_add,ran]⟩

def StepClosed (p q : Program Nat Nat) (r : Nat × Nat → Prop) : Prop :=
  ∀ x, r x → ∀ op, p x.1 = some op → op ≠ .halt →
    ∃ next, successors p q x = some next ∧ ∀ y ∈ next, r y

theorem step_closed {p q : Program Nat Nat} {r : Nat × Nat → Prop}
    (closed : Closed p q r) : StepClosed p q r := fun x member _ _ _ => closed x member

variable {nodes : List (Nat × Nat)} {p : Program Nat Nat}
variable (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
include closed

theorem At.increment {start : V} {a b i s} (here : At nodes start a s)
    (row : p a = some (.inc i b)) : At nodes start b (OpenTuring.Store.set s i (s i+1)) := by
  obtain ⟨actual,member,run⟩ := here
  obtain ⟨next,ok,related⟩ := closed (a,actual) member _ row (by simp)
  cases physical : I0_387.physicalStep actual with
  | none => simp [successors,row,physical] at ok
  | some op =>
    cases op <;> simp [successors,row,physical] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨_,related _ (by simp),run.move physical rfl⟩

theorem At.decrement_zero {start : V} {a b c i s} (here : At nodes start a s)
    (row : p a = some (.dec i c b)) (zero : s i = 0) : At nodes start c s := by
  obtain ⟨actual,member,run⟩ := here
  obtain ⟨next,ok,related⟩ := closed (a,actual) member _ row (by simp)
  cases physical : I0_387.physicalStep actual with
  | none => simp [successors,row,physical] at ok
  | some op =>
    cases op <;> simp [successors,row,physical] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rename_i zeroTarget positiveTarget
    exact ⟨zeroTarget,related _ (by simp),run.move physical (by simp [nextState,zero])⟩

theorem At.decrement_positive {start value : V} {a b c i s} (here : At nodes start a s)
    (row : p a = some (.dec i c b)) (positive : s i = value+1) :
    At nodes start b (OpenTuring.Store.set s i value) := by
  obtain ⟨actual,member,run⟩ := here
  obtain ⟨next,ok,related⟩ := closed (a,actual) member _ row (by simp)
  cases physical : I0_387.physicalStep actual with
  | none => simp [successors,row,physical] at ok
  | some op =>
    cases op <;> simp [successors,row,physical] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rename_i zeroTarget positiveTarget
    exact ⟨positiveTarget,related _ (by simp),run.move physical (by simp [nextState,positive])⟩

omit closed in
theorem At.stop (checked : Closed p I0_387.physicalStep (fun n => n ∈ nodes)) {start : V} {a s} (here : At nodes start a s)
    (row : p a = some .halt) : Stops start := by
  obtain ⟨actual,member,run⟩ := here
  obtain ⟨next,ok,_⟩ := checked (a,actual) member
  cases physical : I0_387.physicalStep actual with
  | none => simp [successors,row,physical] at ok
  | some op =>
    cases op <;> simp [successors,row,physical] at ok
    exact run.stop physical

end I0_387Native.Program
