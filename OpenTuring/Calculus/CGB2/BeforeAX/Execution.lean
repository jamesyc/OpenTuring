/-
The command and parser implementation derives from the CGB2 enumerator.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see the retained notice.
-/
module
public import OpenTuring.Calculus.CGB2.Native
public import OpenTuring.Calculus.CGB2.AxiomPrefix
public import OpenTuring.Machine.Simulation
@[expose] public section

/-! Execution of the CGB2 enumerator with any finite axiom prefix.
The empty prefix is the unextended execution. Soundness and completeness live
in their own components and are not required to execute commands. -/
namespace OpenTuring.Calculus.CGB2.BeforeAX
open OpenTuring.Calculus.CGB2
open OpenTuring.Encoding.Pairing
open OpenTuring.Machine.Simulation (Terminates)

/-- A decoded non-AX command has no prefix insertion or extra parser operand. -/
theorem enumStep_decode_nonAx (E : AxiomPrefix Nat) (st : (EnumeratorState Nat)) (cmd : (Command Nat)) (tail : Nat)
    (decoded : (decodeStep nativeOperations) (if st.pl = 0 then Cantor.pair 0 st.np else st.pl - 1) = (cmd, tail))
    (notAx : ∀ a x y, cmd ≠ .ax a x y) :
    (stepEnumerator nativeOperations) E st = ((stepCommand nativeOperations ⟨[]⟩) cmd st.mem).map
      (fun out => ⟨if st.pl = 0 then st.np + 1 else st.np, tail, out⟩) := by
  cases cmd with
  | ax a x y => exact absurd rfl (notAx a x y)
  | shift | mp => simp only [stepEnumerator, stepWord, decoded, stepCommand, shiftMemory, Option.map_map]; rfl

/-- The AX parser consumes the extra depth operand exactly when the updated
index equals the axiom parameter. Its command step always produces a memory. -/
theorem enumStep_decode_ax (E : AxiomPrefix Nat) (st : (EnumeratorState Nat)) (a x y tail : Nat)
    (decoded : (decodeStep nativeOperations) (if st.pl = 0 then Cantor.pair 0 st.np else st.pl - 1) = (.ax a x y, tail)) :
    let out := ((stepCommand nativeOperations) E (.ax a x y) st.mem).getD ⟨0, 0, 0, 0⟩
    (stepEnumerator nativeOperations) E st = some (if a = st.mem.d + x then
      ⟨if st.pl = 0 then st.np + 1 else st.np, Cantor.unpairRight tail,
        ⟨0, out.w, Cantor.unpairLeft tail, 0⟩⟩
      else ⟨if st.pl = 0 then st.np + 1 else st.np, tail, out⟩) := by
  by_cases equalDepth : a = st.mem.d + x <;>
    simp [stepEnumerator, stepWord, decoded, stepCommand, axOutput, parsedOutput, equalDepth]

def EnumeratorHalts (E : AxiomPrefix Nat) : Prop := Terminates ((stepEnumerator nativeOperations) E) (initialState nativeOperations)

end OpenTuring.Calculus.CGB2.BeforeAX
