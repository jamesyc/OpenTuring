module
import OpenTuring.Calculus.CGB2.BeforeAX.Completeness

set_option warningAsError true in
assert_not_imported OpenTuring.ClassicalProof.Arithmetic.CertificateVerification

open OpenTuring.Calculus.CGB2
open OpenTuring.Encoding.Pairing

-- The command's operands and its unconsumed tail retain their encoded order.
example : (decodeStep nativeOperations) ((wrapCommand nativeOperations) (.ax 0 1 0) 0) = (.ax 0 1 0, 0) := by decide

example : (stepCommand nativeOperations ⟨[]⟩) .shift ⟨1, 0, 0, 0⟩ = none := rfl

-- When the AX index meets the updated depth, execution fetches a replacement
-- depth from the tail and clears the current formula.
example :
    (((stepWord nativeOperations) ⟨[]⟩) ((wrapCommand nativeOperations) (.ax 0 0 0) (Cantor.pair 1 0)) ⟨0, 0, 0, 0⟩).map
        (fun (tail, memory) => (tail, memory.d, memory.t)) = some (0, 1, 0) := rfl

example : OpenTuring.Machine.Simulation.Terminates ((stepEnumerator nativeOperations) ⟨[]⟩) (initialState nativeOperations) ↔ CGB2Proof 1 :=
  ((BeforeAX.enumeratorHalts_iff_inconsistent BeforeAX.Reset.empty).trans BeforeAX.Derives.empty_iff)

open OpenTuring.Calculus.CGB2.BeforeAX

private def emptyPrefix : AxiomPrefix Nat := ⟨[]⟩
private def twoPrefix : AxiomPrefix Nat := ⟨[0, 0]⟩

example (m : (Memory Nat)) : (prepare nativeOperations) emptyPrefix m = m := rfl

example {p : Nat} : Derives emptyPrefix p ↔ CGB2Proof p := Derives.empty_iff

example : EnumeratorHalts emptyPrefix ↔ CGB2Proof 1 :=
  (enumeratorHalts_iff_inconsistent Reset.empty).trans Derives.empty_iff

private def twoResetWord : List (Command Nat) :=
  [.ax 0 0 0, .shift, .shift, .shift, .shift, .shift, .shift, .shift, .mp 0]

private def twoReset : Reset twoPrefix :=
  Reset.ofSuffix [] 0 0 rfl (by simp [cI])

example : twoReset.word = twoResetWord := rfl

example : EnumeratorHalts twoPrefix ↔ Inconsistent twoPrefix :=
  enumeratorHalts_iff_inconsistent twoReset

example (a b c d e : Nat) : Compiles (⟨[a, b, c, d, e]⟩ : AxiomPrefix Nat) e :=
  compiles_axiom (by simp)

example (t x w d h : Nat) :
    RunsToOrHalts nativeOperations emptyPrefix (popWord emptyPrefix) ⟨t, Cantor.pair x w, d, h⟩ ⟨t, w, 0, x⟩ :=
  popWord_ok t x w d h
