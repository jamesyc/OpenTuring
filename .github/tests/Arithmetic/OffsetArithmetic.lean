module
import OpenTuring.Arithmetic.Offset.StandardReplay

open OpenTuring.Machine.Offset OpenTuring.Arithmetic.Machine.Offset
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

example : (haltsDef (⟨7⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard)).val.Evalb (![] : Fin 0 → Nat) :=
  (haltsDef_nat (⟨7⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard)).2 ⟨1, ⟨1, 0, 0⟩, by decide, by decide⟩

example {format : OpenTuring.Machine.Packed.RowFormat} {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {table : Table format} {n : Nat} {c : Config}
    (ran : OpenTuring.PartialRun.advance (step table) (blank 0) n = some c) :
    atTime table (n : M) = modelConfig c.state (c.left : M) (c.right : M) :=
  replay_of_run ran

-- Arithmetic encoding follows the supplied native format at every width.
example (format : OpenTuring.Machine.Packed.RowFormat) (table : Table format) :
    (haltsDef table).val.Evalb (![] : Fin 0 → Nat) ↔
      OpenTuring.PartialRun.Halts (step table) (blank 0) := haltsDef_nat table
