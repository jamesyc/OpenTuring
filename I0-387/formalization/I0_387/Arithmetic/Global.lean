module
public import I0_387.Arithmetic.Alias
public import I0_387.Comparison.Verified
public import I0_387.Comparison.Relation
public import I0_387.SourceBoot

@[expose] public section

/-! Bind the model runtime to the fully checked literal source relation and
to the exact blank-tape prefix. All register values after this prefix remain
model values; no standardness premise is introduced. -/
namespace I0_387Native.Program
open I0_387 OpenTuring.RegisterMachine.Observable
open OpenTuring.Machine.Offset OpenTuring.Arithmetic.Machine.Offset
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The verified relation is finite, independently of any model clock. -/
def sourceNodes : List (Nat × Nat) := Comparison.nodes

theorem mem_sourceNodes {x : Nat × Nat} : x ∈ sourceNodes ↔ Comparison.R x := Iff.rfl

theorem source_closed : Closed SourceControl.sourceStep physicalStep (fun n => n ∈ sourceNodes) := by
  intro x member
  obtain ⟨ns,ok,related⟩ := Comparison.closed Comparison.allRows x (mem_sourceNodes.mp member)
  exact ⟨ns,ok,fun y hy => mem_sourceNodes.mpr (related y hy)⟩

theorem source_steps : StepClosed SourceControl.sourceStep physicalStep (fun n => n ∈ sourceNodes) :=
  step_closed source_closed

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def joinedStore : I0_387Native.Physical.Store V :=
  fun i => (SourceBoot.read SourceBoot.joined i : V)

private theorem push_cast (b : Bool) (n : Nat) : modelPush b (n : V) = (push b n : V) := by
  simp [modelPush,push,add_comm]

private theorem fold_cast (bits : List Bool) (n : Nat) :
    bits.foldr modelPush (n : V) = ((bits.foldr push n : Nat) : V) := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp only [List.foldr_cons,ih,push_cast]

private theorem ones_cast (n t : Nat) :
    Unary.ones (n : V) (t : V) = (I0_387.Unary.ones n t : V) := by
  induction n with
  | zero => simp [I0_387.Unary.ones]
  | succ n ih =>
    rw [Nat.cast_succ,Unary.ones_succ,ih]
    exact push_cast true _

private theorem file_cast (xs : List Nat) (tail : Nat) :
    Unary.file (xs.map fun n : Nat => (n : V)) (tail : V) = (I0_387.Unary.file xs tail : V) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Unary.ones ((x : V)+1) (Unary.z (Unary.file (xs.map (Nat.cast : Nat → V)) (tail : V))) =
      (I0_387.Unary.ones (x+1) (I0_387.Unary.z (I0_387.Unary.file xs tail)) : V)
    rw [ih,←Nat.cast_succ]
    change Unary.ones ((x+1 : Nat) : V) (modelPush false (I0_387.Unary.file xs tail : V)) = _
    rw [push_cast,ones_cast]

private def rightNat (gap : Nat) (xs : List Nat) :=
  I0_387.Unary.ones gap (I0_387.Unary.z (I0_387.Unary.z (I0_387.Unary.file xs 0)))

private theorem frame_cast (a gap l : Nat) (xs : List Nat) :
    Physical.fullFrame a (gap : V) (l : V) (xs.map (Nat.cast : Nat → V)) =
      modelConfig (I0_387.Physical.boundary a).state
        (((I0_387.Physical.boundary a).left.foldr push l : Nat) : V)
        (((I0_387.Physical.boundary a).right.foldr push (rightNat gap xs) : Nat) : V) := by
  unfold Physical.fullFrame Physical.rightWord
  have tail := file_cast (V := V) xs 0
  simp only [Nat.cast_zero] at tail
  rw [tail]
  change modelWindow (I0_387.Physical.boundary a) (l : V)
    (Unary.ones (gap : V) (modelPush false (modelPush false (I0_387.Unary.file xs 0 : V)))) = _
  rw [push_cast,push_cast,ones_cast]
  simp only [modelWindow,fold_cast,rightNat]

attribute [local irreducible] Physical.fullFrame At AtPhysical I0_387.offsetMachine trace sourceNodes

theorem joined_frame : Physical.fullFrame 44 (0 : V) 0 (Physical.layout joinedStore) =
    modelConfig 202 (2 : V) 0x7f5fdaab9fffffffffffffd3 := by
  unfold Physical.layout joinedStore
  let xs := I0_387.Physical.logicalSlot.map (SourceBoot.read SourceBoot.joined)
  have left : (I0_387.Physical.boundary 44).left.foldr push 0 = 2 := by decide +kernel
  have right : (I0_387.Physical.boundary 44).right.foldr push (rightNat 0 xs) =
      0x7f5fdaab9fffffffffffffd3 := by decide +kernel
  have eq := frame_cast (V := V) 44 0 0 xs
  rw [left,right] at eq
  simpa only [Nat.cast_zero,Nat.cast_ofNat,I0_387.Physical.boundary,xs,List.map_map,Function.comp_def] using eq

/-- The actual machine, started on its blank tape, reaches the finite
source join used by the scheduler. -/
theorem joined_at : At sourceNodes (0 : V) 77 joinedStore := by
  unfold At AtPhysical ModelReaches
  refine ⟨44,mem_sourceNodes.mpr Comparison.joined,0,0,(15152 : V),?_⟩
  rw [trace_from_blank,startup_model,joined_frame]

theorem joined_seen : Seen SourceControl.sourceStep sourceNodes (0 : V) 77 joinedStore :=
  joined_at.seen

end I0_387Native.Program
