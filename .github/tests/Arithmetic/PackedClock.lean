module
import OpenTuring.Arithmetic.StandardReplay

open OpenTuring.Arithmetic.Machine (haltsFromDef_nat)

open OpenTuring.Machine.Packed OpenTuring.Arithmetic.Machine

private def start : Configuration := ⟨0, 4, 3⟩

/-- The scanned bit selects the second row, a right move to the halt state. -/
example : (haltsFromDef (Machine.ofLiteral ⟨3⟩ 1 160) (encodeLiteral start)).val.Evalb
    (![] : Fin 0 → Nat) :=
  (haltsFromDef_nat _ _).mpr ⟨1, ⟨1, 8, 1⟩, by decide, by decide⟩

example : (haltsFromDef (Machine.ofLiteral ⟨12⟩ 1 81920) (encodeLiteral start)).val.Evalb
    (![] : Fin 0 → Nat) :=
  (haltsFromDef_nat _ _).mpr ⟨1, ⟨1, 8, 1⟩, by decide, by decide⟩
