module
public import ZF159.Literal
public import Turing.Theory.ZF.Axioms
public import Turing.SetTheory.BinaryHistory.Basic

@[expose] public section
namespace ZF159
open Turing.Logic.Membership Turing.SetTheory.Arithmetic

/-- The partial transition table read directly from the challenge rows. -/
def literalTable : Turing.Machine.Binary.Transition (Fin 159) := fun q b =>
  let action := Literal.lookup q b
  action.2.2.map fun next => ⟨action.1, if action.2.1 = 1 then .right else .left, next⟩

/-- The sentence must express this exact machine's internal blank-tape
halting history in every membership structure, at every assignment. -/
def RepresentsHalting (p : Formula) : Prop :=
  Closed p ∧ ∀ (V : Type) (E : V → V → Prop) (s : Nat → V),
    eval E p s ↔ HaltingHistory E (BinaryStep E Fin.val literalTable)
      (BlankStart E 0) (MissingBinaryRow E Fin.val literalTable)

end ZF159
