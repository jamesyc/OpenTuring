module
import OpenTuring.Machine.Packed.BinaryTable

open OpenTuring.Machine.Binary OpenTuring.Machine.Packed

private def table : Transition (Fin 2) := fun q _ =>
  if q = 0 then some (Action.checked false .right 1) else none

example : (Machine.ofBinaryTable ⟨1⟩ 1 table).toOption.isSome := by decide
example : (Machine.ofBinaryTable ⟨1⟩ 2 table).toOption.isNone := by decide

private def rows : List Row := [⟨1, false, true⟩, ⟨1, false, true⟩]

example {m : Machine ⟨1⟩} (ok : Machine.ofBinaryTable ⟨1⟩ 1 table = .ok m) :
    m.table.SourceIdentity 2 rows :=
  Machine.ofBinaryTable_sourceIdentity ok (by decide) rows (by decide)

example {a b : Table ⟨1⟩} (ha : a.SourceIdentity 2 rows) (hb : b.SourceIdentity 2 rows) :
    a = b := ha.unique hb
