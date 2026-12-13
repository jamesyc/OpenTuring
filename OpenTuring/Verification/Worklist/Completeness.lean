module
public import OpenTuring.Verification.Worklist

/-! Finite-graph completeness with fuel measured in queue removals. Duplicate
frontier entries consume fuel even when their rows were already visited. -/
@[expose] public section

namespace OpenTuring.Verification.Worklist

universe u
variable {α : Type u} [DecidableEq α]

private theorem visitFrom_complete {next : α → Option (List α)} {nodes : List α} {K : Nat}
    (rows : ∀ x ∈ nodes, ∃ children, next x = some children ∧
      (∀ y ∈ children, y ∈ nodes) ∧ children.length ≤ K)
    {fuel processed : Nat} {seen pending unseen : List α}
    (listed : ∀ x ∈ pending, x ∈ nodes)
    (covered : ∀ x ∈ nodes, x ∈ seen ∨ x ∈ unseen)
    (enough : pending.length + unseen.length * K ≤ fuel) :
    (visitFrom next fuel processed seen pending).isClosed = true := by
  induction fuel generalizing processed seen pending unseen with
  | zero =>
    cases pending with
    | nil => rfl
    | cons x rest => simp only [List.length_cons] at enough; omega
  | succ fuel ih =>
    cases pending with
    | nil => rfl
    | cons x rest =>
      by_cases old : x ∈ seen
      · simp only [visitFrom, old, ↓reduceIte]
        apply ih (unseen := unseen)
        · exact fun y hy => listed y (List.mem_cons_of_mem x hy)
        · exact covered
        · simp only [List.length_cons] at enough
          omega
      · have present : x ∈ nodes := listed x (by simp)
        have fresh : x ∈ unseen := (covered x present).resolve_left old
        obtain ⟨children, decoded, edges, bounded⟩ := rows x present
        simp only [visitFrom, old, ↓reduceIte, decoded]
        apply ih (unseen := unseen.erase x)
        · intro y hy
          rcases List.mem_append.mp hy with child | later
          · exact edges y child
          · exact listed y (List.mem_cons_of_mem x later)
        · intro y hy
          by_cases same : y = x
          · exact .inl (by simp [same])
          · rcases covered y hy with before | remaining
            · exact .inl (List.mem_cons_of_mem x before)
            · exact .inr ((List.mem_erase_of_ne same).mpr remaining)
        · have removed : (unseen.erase x).length + 1 = unseen.length := by
            rw [List.length_erase_of_mem fresh]
            have positive : 0 < unseen.length := List.length_pos_iff.mpr (List.ne_nil_of_mem fresh)
            omega
          have expansion : unseen.length * K = (unseen.erase x).length * K + K := by
            rw [← removed, Nat.add_mul, Nat.one_mul]
          simp only [List.length_cons] at enough
          simp only [List.length_append]
          omega

/-- A finite closed list with at most `K` children per row is enough to prove
success. The budget counts queue removals, including duplicates, so
`1 + nodes.length * K` is sufficient. Repeated nodes in `nodes` merely increase
the bound. The decoder may be undefined outside the supplied list. -/
theorem check_complete {next : α → Option (List α)} (nodes : List α) (K : Nat)
    {start : α} (present : start ∈ nodes)
    (rows : ∀ x ∈ nodes, ∃ children, next x = some children ∧
      (∀ y ∈ children, y ∈ nodes) ∧ children.length ≤ K)
    {fuel : Nat} (enough : 1 + nodes.length * K ≤ fuel) :
    check next fuel start = true := by
  apply visitFrom_complete (next := next) rows (unseen := nodes)
  · intro x hx
    simpa using (show x = start from List.mem_singleton.mp hx) ▸ present
  · exact fun x hx => .inr hx
  · simpa only [List.length_cons, List.length_nil, Nat.zero_add] using enough

end OpenTuring.Verification.Worklist
