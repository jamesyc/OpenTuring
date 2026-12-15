module

public import NFCS149.RegisterBank

/-! Native macro contracts for the freshly assembled NFCS149 program.
The shared arithmetic proofs are instantiated in physical register order
O,T,R,B,C,L,S,W. Original source addresses are mapped through the literal
program's address vector, retaining the compressed control-label type.
-/

@[expose] public section
namespace NFCS149.RegisterMacros
open OpenTuring OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Macros
open NFCS149.RegisterProgram

/-- Bounded binary lookup in the sorted literal address table. No semantic
claim is inferred from the lookup algorithm: every used macro shape is checked
against the actual instruction table by the Lean kernel. -/
def addressIndex (address : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, lower, upper =>
    if lower < upper then
      let middle := (lower + upper) / 2
      if middle < 2177 then
        let value := originalLabels.get middle
        if address = value then middle
        else if value < address then addressIndex address fuel (middle + 1) upper
        else addressIndex address fuel lower middle
      else 0
    else 0

/-- Total original-address lookup. Twelve comparisons suffice for this finite
table; missing addresses receive a default index and cannot pass a mismatching
instruction certificate. -/
def label (address : Nat) : Label :=
  ⟨addressIndex address 12 0 2177 % 2177, Nat.mod_lt _ (by decide)⟩

export CantorStack (bank set_O set_T set_R set_B set_C set_L set_S set_W
  pair_stack pair_double unpair_stack unpair_word push_zero push_r push_b push_c star)

abbrev MoveAt (pc : Nat) (source target : Register) (finish : Nat)
    (execution : Program Register Label := program) : Prop :=
  CantorStack.MoveAt label pc source target finish execution

abbrev CopyAt (pc : Nat) (source first second : Register) (finish : Nat)
    (execution : Program Register Label := program) : Prop :=
  CantorStack.CopyAt label pc source first second finish execution

abbrev UnpairAt (pc : Nat) (source : Register) (finish : Nat)
    (execution : Program Register Label := program) : Prop :=
  CantorStack.UnpairAt label pc source finish execution

abbrev PairAt (pc : Nat) (target : Register) (twice : Bool) (finish : Nat)
    (execution : Program Register Label := program) : Prop :=
  CantorStack.PairAt label pc target twice finish execution

abbrev PushAt (pc : Nat) (source : Option Register) (finish : Nat)
    (execution : Program Register Label := program) : Prop :=
  CantorStack.PushAt label pc source finish execution

abbrev StarAt (pc finish : Nat) (execution : Program Register Label := program) : Prop :=
  CantorStack.StarAt label pc finish execution

/-- The cold program stops before the first selection of the absent W register. -/
def beforeWordProgram : Program Register Label :=
  program.guardRegisters (fun r => decide (r.val < 7))

@[simp] theorem beforeWord_inc (pc next : Label) (r : Register) (allowed : r.val < 7) :
    beforeWordProgram pc = .inc r next ↔ program pc = .inc r next :=
  Instruction.guardRegisters_eq_inc _ _ _ _ (by simpa using allowed)

@[simp] theorem beforeWord_dec (pc zero positive : Label) (r : Register) (allowed : r.val < 7) :
    beforeWordProgram pc = .decNZ r zero positive ↔ program pc = .decNZ r zero positive :=
  Instruction.guardRegisters_eq_decNZ _ _ _ _ _ (by simpa using allowed)

end NFCS149.RegisterMacros
