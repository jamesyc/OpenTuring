module
public import OpenTuring.RegisterMachine.CantorStack
public import OpenTuring.Encoding.Pairing.Cantor.Stack
public import OpenTuring.Search.ProofCommands

/-! A descending rank loop for a physical row generator. -/
@[expose] public section
namespace OpenTuring.RegisterMachine.CantorStack
open OpenTuring.RegisterMachine.Macros OpenTuring.Encoding.Pairing OpenTuring.Search.ProofCommands

/-- The last value in a batch remains in T and the preceding ones are
saved in S, newest first. At positive ranks the next batch saves T too;
at rank zero the loop exits with T still live, not on the saved stack. -/
theorem rank_loop {Label : Type u} {execution : Program Register Label}
    {entry check exit increment : Label}
    (rows : Rows) (last : Nat → Nat → Nat → Nat) (rest : Nat → Nat → Nat → List Nat)
    (kept_zero : ∀ b c, rows.values 0 b c = rest 0 b c)
    (kept_positive : ∀ r b c, rows.values (r + 1) b c = last (r + 1) b c :: rest (r + 1) b c)
    (batch : ∀ top r b c stack w, Walk execution ⟨entry, bank 0 top r b c 0 stack w⟩
      ⟨check, bank 0 (last r b c) r b c 0 (Cantor.pack (rest r b c) (Cantor.pair top stack)) w⟩)
    (loopRow : execution check = .decNZ 2 exit increment)
    (cacheRow : execution increment = .inc 4 entry)
    (rank cache top b stack w : Nat) :
    Walk execution ⟨entry, bank 0 top rank b (cache + 1) 0 stack w⟩
      ⟨exit, bank 0 (last 0 b (cache + rank + 1)) 0 b
        (cache + rank + 1) 0
        (Cantor.pack (rows.generate cache b rank) (Cantor.pair top stack)) w⟩ := by
  induction rank generalizing cache top stack with
  | zero =>
      refine (batch top 0 b (cache + 1) stack w).trans ?_
      simpa only [Nat.add_zero, Rows.generate,
        kept_zero] using
        Walk.zero loopRow
          (bank 0 (last 0 b (cache + 1)) 0 b (cache + 1) 0
            (Cantor.pack (rest 0 b (cache + 1)) (Cantor.pair top stack)) w) rfl
  | succ rank ih =>
      refine (batch top (rank + 1) b (cache + 1) stack w).trans ?_
      refine (Walk.dec loopRow _ rank rfl).trans ?_
      rw [set_R]
      refine (Walk.inc cacheRow _).trans ?_
      have getC : bank 0 (last (rank + 1) b (cache + 1)) rank b
          (cache + 1) 0 (Cantor.pack (rest (rank + 1) b (cache + 1))
            (Cantor.pair top stack)) w 4 = cache + 1 := rfl
      rw [getC, set_C]
      have recurse := ih (cache + 1) (last (rank + 1) b (cache + 1))
        (Cantor.pack (rest (rank + 1) b (cache + 1)) (Cantor.pair top stack))
      have count : cache + (rank + 1) + 1 = cache + 1 + rank + 1 := by omega
      rw [count]
      simpa only [Rows.generate, kept_positive, Cantor.pack_append, Cantor.pack_cons] using recurse

end OpenTuring.RegisterMachine.CantorStack
