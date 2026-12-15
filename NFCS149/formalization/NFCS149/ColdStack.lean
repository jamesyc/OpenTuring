module

public import NFCS149.Commands
public import OpenTuring.Encoding.Pairing.Cantor.Stack
public import OpenTuring.Search.ProofCommands.Observation

/-! The finite source stack at the exceptional installation of register W.
The large numerical entries are handled symbolically by the shared Cantor
stack laws. The tape/program prefix reaching this stack is a separate result.+-/

@[expose] public section
namespace NFCS149.ColdStack
open NFCS149.Calculus NFCS149.Commands
open OpenTuring.Search.ProofCommands
open OpenTuring.Calculus.BinaryImplication
open OpenTuring.Encoding.Pairing.Cantor

theorem row_cache_le (row : Row) (a b c : Nat) : c ≤ value row a b c := by
  cases row with
  | konst => rw [value_konst]; exact atom_right_le _ _
  | tester =>
    rw [value_tester]
    exact Nat.le_trans (atom_right_le b c) (Nat.le_of_lt (imp_left_lt _ _))
  | extensional =>
    rw [value_extensional]
    exact Nat.le_trans (atom_right_le a c)
      (Nat.le_trans (atom_right_le _ _) (atom_right_le _ _))
  | congruence =>
    rw [value_congruence]
    exact Nat.le_trans (atom_right_le b c)
      (Nat.le_trans (atom_right_le _ _) (Nat.le_of_lt (imp_right_lt _ _)))
  | composition =>
    rw [value_composition]
    exact Nat.le_trans (atom_right_le a c)
      (Nat.le_trans (atom_right_le _ _) (atom_right_le _ _))
  | transitivity =>
    rw [value_transitivity]
    exact Nat.le_trans (atom_right_le b c)
      (Nat.le_trans (Nat.le_of_lt (imp_right_lt _ _)) (Nat.le_of_lt (imp_right_lt _ _)))
  | cantorian => exact Nat.le_of_lt (cantorian_above_cache a b c)

theorem kept_cache_le (a b c x : Nat) (member : x ∈ kept a b c) : c ≤ x := by
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp member
  exact row_cache_le row a b c

theorem generated_cache_lt (cache parameter rank x : Nat)
    (member : x ∈ rows.generate cache parameter rank) : cache < x := by
  induction rank generalizing cache with
  | zero =>
    have bound := kept_cache_le 0 parameter (cache + 1) x member
    omega
  | succ rank induction =>
    rw [Rows.generate] at member
    rcases List.mem_append.mp member with earlier | latest
    · have bound := induction (cache + 1) earlier; omega
    · have bound := kept_cache_le (rank + 1) parameter (cache + 1) x latest; omega

/-- The rank-zero final row has been discarded and its predecessor is in C.
These are the remaining entries above the old numerical tail 49. -/
def beforeBorrow : List Nat := (rows.generate 30 0 9).tail ++ [H 30]

theorem beforeBorrow_length : beforeBorrow.length = 69 := by
  simp only [beforeBorrow, List.length_append, List.length_tail, generated_list_length,
    List.length_cons, List.length_nil]

theorem beforeBorrow_lower (x : Nat) (member : x ∈ beforeBorrow) : 30 ≤ x := by
  rcases List.mem_append.mp member with batch | header
  · have bound := generated_cache_lt 30 0 9 x (List.mem_of_mem_tail batch)
    omega
  · have same : x = H 30 := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using header
    subst x
    exact Nat.le_of_lt (imp_right_lt 0 30)

theorem beforeBorrow_positive : 0 < pack beforeBorrow 49 := pack_pos _ (by decide)

/-- Installation borrows one unit through every earlier packed entry. -/
def observations : List Nat := beforeBorrow.map (· + 1) ++ [6]

theorem observations_length : observations.length = 70 := by
  simp only [observations, List.length_append, List.length_map, beforeBorrow_length,
    List.length_cons, List.length_nil]

theorem observations_ne_two (x : Nat) (member : x ∈ observations) : x ≠ 2 := by
  rcases List.mem_append.mp member with raised | last
  · obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp raised
    have bound := beforeBorrow_lower old oldMember
    omega
  · have same : x = 6 := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using last
    omega

theorem borrowed_stack :
    pack beforeBorrow 49 - 1 = pack observations (pair 2 0) := by
  rw [pack_borrow beforeBorrow (by decide), observations, pack_append]
  rfl

theorem drain_no_detection :
    ¬SourceHit (feed 0 (observations ++ [2])) (pops 70) := by
  rw [← observations_length]
  exact not_hit_pops_feed rows E 2 0 2 observations [] observations_ne_two

theorem drain_final :
    sourceRun (feed 0 (observations ++ [2])) (pops 70) = ⟨0, [], 2, 0⟩ := by
  rw [← observations_length]
  exact discard rows E 0 2 observations []

end NFCS149.ColdStack
