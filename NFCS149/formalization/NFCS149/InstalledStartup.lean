module
public import NFCS149.RegisterWord
public import NFCS149.ColdStack

/-! Symbolic normalization after the exceptional outer-register installation.
The proof handles all seventy large observations through list induction and
never computes the corresponding astronomical Cantor encodings.
-/
@[expose] public section
namespace NFCS149.InstalledStartup
open OpenTuring OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Macros
open OpenTuring.Encoding.Pairing
open NFCS149.RegisterProgram NFCS149.RegisterMacros

/-- An installed zero W first produces a comparison, then drains any finite
safe stack ending in a positive bottom value and refills from that bottom. -/
theorem normalize_safe_stack (cache bottom : Nat) (front : List Nat)
    (nonempty : front ≠ []) (positive : 0 < bottom)
    (safe : ∀ value ∈ front, value ≠ 2) :
    Walk program ⟨label 9, bank 0 0 0 0 cache 0 (Cantor.pack front (Cantor.pair bottom 0)) 0⟩
      ⟨label 8, bank 0 0 0 0 0 0 (Cantor.pair (bottom + 1) 0) bottom⟩ := by
  cases front with
  | nil => exact (nonempty rfl).elim
  | cons head tail =>
      refine (RegisterWord.installed_fields cache (Cantor.pair head (Cantor.pack tail (Cantor.pair bottom 0)))).trans ?_
      have remaining : 0 < Cantor.pack tail (Cantor.pair bottom 0) :=
        Cantor.pack_pos tail (Cantor.positive_left positive 0)
      refine (RegisterMode.original (RegisterMode.zero_compare_pop cache head
        (Cantor.pack tail (Cantor.pair bottom 0)) 0 remaining)).trans ?_
      refine (RegisterWord.drain 0 0 bottom (head :: tail) positive safe).trans ?_
      simpa only [Nat.zero_add] using RegisterWord.refill 0 0 0 bottom 0

/-- The exact borrowed cold stack reaches the first ordinary refill epoch. -/
theorem installed_to_epoch (cache : Nat) :
    Walk program ⟨label 9,
      bank 0 0 0 0 cache 0 (Cantor.pack ColdStack.beforeBorrow 49 - 1) 0⟩
      ⟨label 8, bank 0 0 0 0 0 0 (Cantor.pair 3 0) 2⟩ := by
  rw [ColdStack.borrowed_stack]
  apply normalize_safe_stack cache 2 ColdStack.observations
  · intro empty
    have length := ColdStack.observations_length
    rw [empty] at length
    contradiction
  · decide
  · exact ColdStack.observations_ne_two

end NFCS149.InstalledStartup
