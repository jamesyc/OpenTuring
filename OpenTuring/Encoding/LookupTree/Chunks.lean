module

public import OpenTuring.Encoding.LookupTree

/-! Read a flat sequence from a lookup tree of fixed-width chunks. The last
chunk may be short; neither its padding nor extra leaves are part of the data. -/
@[expose] public section
namespace OpenTuring.Encoding.LookupTree

private theorem chunk_lookup (xss : List (List α)) {width : Nat} (pos : 0 < width)
    (full : xss.dropLast.all (fun xs => xs.length == width) = true)
    (i : Nat) (bound : i / width < xss.length) :
    xss.flatten[i]? = xss[i / width]?.bind (fun xs => xs[i % width]?) := by
  induction xss generalizing i with
  | nil => simp at bound
  | cons xs rest ih =>
    cases rest with
    | nil =>
      have small : i < width := by
        rw [Nat.div_lt_iff_lt_mul pos] at bound
        simpa using bound
      simp [Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
    | cons ys tail =>
      simp only [List.dropLast_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at full
      rw [List.flatten_cons]
      by_cases small : i < width
      · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
        rfl
      · have step : i / width = (i - width) / width + 1 := by
          simpa only [Nat.sub_add_cancel (Nat.le_of_not_lt small)] using
            Nat.add_div_right (i - width) pos
        rw [List.getElem?_append_right (by omega), full.1, step, List.getElem?_cons_succ,
          ih full.2 (i - width) (by rw [List.length_cons] at bound; omega),
          ← Nat.mod_eq_sub_mod (Nat.le_of_not_lt small)]

/-- The bounded lookup reads the original element, independently of the
fallback value and any certificates or metadata stored alongside each chunk. -/
theorem get_chunk_eq (table : LookupTree β) (data : β → List α) {count width : Nat}
    (pos : 0 < width) {items : List α}
    (flat : ((List.range count).map (fun i => data (table.get i))).flatten = items)
    (full : ((List.range count).map (fun i => data (table.get i))).dropLast.all
      (fun xs => xs.length == width) = true)
    (i : Nat) (valid : i < items.length) (bound : i / width < count) (fallback : α) :
    (data (table.get (i / width))).getD (i % width) fallback = items[i] := by
  have found := chunk_lookup _ pos full i (by simpa only [List.length_map, List.length_range] using bound)
  rw [flat, List.getElem?_eq_getElem valid, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; exact bound), List.getElem_range] at found
  simp only [Option.map_some, Option.bind_some] at found
  rw [List.getD_eq_getElem?_getD, ← found]
  rfl

end OpenTuring.Encoding.LookupTree
