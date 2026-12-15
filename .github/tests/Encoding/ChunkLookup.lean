module

import OpenTuring.Encoding.LookupTree.Chunks

open OpenTuring.Encoding

-- Non-power-of-two width, short last chunk, and an arbitrary fallback.
private def table : LookupTree (List Nat) := .branch (.leaf [4,3,2]) (.leaf [1])

example (fallback : Nat) (i : Fin 4) :
    (table.get (i.val / 3)).getD (i.val % 3) fallback = [4,3,2,1][i.val] :=
  table.get_chunk_eq id (count := 2) (width := 3) (items := [4,3,2,1])
    (by decide) rfl rfl i.val (by simp) (by omega) fallback
