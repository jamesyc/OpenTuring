module
public import OpenTuring.RegisterMachine.Tape.DecoderFrameArithmetic

/-! Reachability of unary register frames at model-internal times. -/
@[expose] public section
namespace OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout
open OpenTuring.Machine.Packed OpenTuring.Arithmetic.Machine OpenTuring.Machine.Tape OpenTuring.Machine.Tape.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {format : RowFormat} (layout : UnaryLayout) (machine : Machine format) (width : Nat)

/-- The spare width may be nonstandard. -/
def Reachable (pc : List Bool) (rs : Nat → M) : Prop :=
  ∃ e : M, Reaches machine 0 (code (layout.frameAtLeast pc width «variables») (layout.values rs e))

variable {pc dst : List Bool} {r : Nat} {rs : Nat → M}

local notation "frame" => layout.frameAtLeast
local notation "reading" => FrameReading.arithmetic M

theorem inc (hr : r < layout.count) (len : dst.length ≤ width)
    (edge : RealizesIn (M := M) machine (frame pc width «variables»)
      (frame dst (width+1) (Store.set «variables» r [.bit true, .rep r])))
    (atPC : layout.Reachable machine width pc rs) :
    layout.Reachable machine width dst (Store.set rs r (rs r + 1)) := by
  obtain ⟨e, reached⟩ := atPC
  have moved := edge (layout.values rs e)
  have h := (reading).increment layout dst width len r hr rs e
  simp only [FrameReading.arithmetic] at h
  rw [h] at moved
  exact ⟨e+1, reached.trans moved⟩

theorem jump (edge : RealizesIn (M := M) machine (frame pc width «variables») (frame dst width «variables»))
    (atPC : layout.Reachable machine width pc rs) : layout.Reachable machine width dst rs := by
  obtain ⟨e, reached⟩ := atPC
  exact ⟨e, reached.trans (edge (layout.values rs e))⟩

theorem dec_zero (hr : r < layout.count)
    (edge : RealizesIn (M := M) machine (frame pc width (Store.set «variables» r []))
      (frame dst width (Store.set «variables» r [])))
    (zero : rs r = 0) (atPC : layout.Reachable machine width pc rs) :
    layout.Reachable machine width dst rs := by
  obtain ⟨e, reached⟩ := atPC
  have moved := edge (layout.values rs e)
  have h := (reading).empty layout pc width r hr rs e zero
  have k := (reading).empty layout dst width r hr rs e zero
  simp only [FrameReading.arithmetic] at h k
  rw [h,k] at moved
  exact ⟨e, reached.trans moved⟩

theorem dec_pos (hr : r < layout.count) (len : dst.length ≤ width)
    (edge : RealizesIn (M := M) machine (frame pc width (Store.set «variables» r [.bit true, .rep r]))
      (frame dst (width+1) «variables»))
    (nonzero : rs r ≠ 0) (atPC : layout.Reachable machine width pc rs) :
    layout.Reachable machine width dst (Store.set rs r (rs r - 1)) := by
  obtain ⟨e, reached⟩ := atPC
  let next := Store.set rs r (rs r - 1)
  have moved := edge (layout.values next e)
  have added : rs r - 1 + 1 = rs r :=
    tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_of_ne_zero nonzero))
  have h := (reading).decrement_source layout pc width r hr rs e (rs r-1) added
  have k := (reading).grow layout dst width len next e
  simp only [FrameReading.arithmetic] at h k
  rw [h,k] at moved
  exact ⟨e+1, reached.trans moved⟩

/-- A verified exit from a reachable frame witnesses internal blank-tape halting. -/
theorem stop (exit : ∀ v : Nat → M, ∃ out : WordConfig, out.q = machine.workingStates ∧
    Reaches machine (code (frame pc width «variables») v) (code out v))
    (atPC : layout.Reachable machine width pc rs) :
    (haltsDef machine).val.Evalb (![] : Fin 0 → M) := by
  obtain ⟨e, reached⟩ := atPC
  obtain ⟨out, q, edge⟩ := exit (layout.values rs e)
  obtain ⟨time, runTo⟩ := reached.trans edge
  apply (haltsDef_eval machine).mpr
  refine ⟨time, ?_⟩
  rw [runTo]
  cases dir : out.right <;> simp [Model.code, pose, q, dir, fromLeft, encode]

end OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout
