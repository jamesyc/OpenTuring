module
public import OpenTuring.RegisterMachine.Blocks.Patterns
public import OpenTuring.Arithmetic.FullInduction
public import OpenTuring.Encoding.Pairing.ModelDecode

@[expose] public section
namespace OpenTuring.RegisterMachine.Blocks.Eight
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
variable {V : Type} [ORingStructure V]
variable {N : Nat} [NeZero N] {program : Program Reg (Fin N)}

/-- An execution relation is definable when both endpoints are given
by definable register expressions. The control labels are fixed. -/
def DefinableRun (run : Nat → Bank V → Nat → Bank V → Prop) : Prop :=
  ∀ {l : Nat} {i j : Nat} {f g : (Fin l → V) → Bank V},
    (∀ r, Language.DefinableFunction ℒₒᵣ (fun v => (f v).get r)) →
    (∀ r, Language.DefinableFunction ℒₒᵣ (fun v => (g v).get r)) →
    Language.Definable ℒₒᵣ (fun v => run i (f v) j (g v))

/-- A block proof uses only primitive transitions and composition.
Induction is unrestricted for native runs and requires a definable
invariant for internal arithmetic. -/
structure Execution (program : Program Reg (Fin N)) (V : Type) [ORingStructure V] where
  run : Nat → Bank V → Nat → Bank V → Prop
  refl : ∀ i s, run i s i s
  join : ∀ {i j k s t u}, run i s j t → run j t k u → run i s k u
  inc : ∀ {i r j}, incAt program i r j → ∀ s, run i s j (s.put r (s.get r + 1))
  zero : ∀ {i r k j}, decAt program i r k j → ∀ s, s.get r = 0 → run i s j s
  dec : ∀ {i r k j}, decAt program i r k j → ∀ s x, s.get r = x+1 → run i s k (s.put r x)
  jump : ∀ {i j}, jumpAt program i j → ∀ s, run i s j s
  induct : ∀ {P : V → Prop}, (DefinableRun run → ℒₒᵣ-predicate P) →
    P 0 → (∀ x, P x → P (x+1)) → ∀ x, P x

theorem Execution.induction (E : Execution program V) {P : V → Prop}
    (defined : DefinableRun E.run → ℒₒᵣ-predicate P) (zero : P 0)
    (succ : ∀ x, P x → P (x+1)) : ∀ x, P x :=
  E.induct defined zero succ

theorem Execution.run.trans {E : Execution program V} {i j k : Nat} {s t u : Bank V}
    (a : E.run i s j t) (b : E.run j t k u) : E.run i s k u := E.join a b

end OpenTuring.RegisterMachine.Blocks.Eight
