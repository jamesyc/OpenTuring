module
import OpenTuring.Compiler.Costs
import OpenTuring.Compiler.Factorization

open OpenTuring.Compiler OpenTuring.Machine.Packed
open OpenTuring.RegisterMachine (IndexedDAG)

-- The semantics-preserving normalizer can increase the expanded node count.
private def threeHalts : Program (Fin 12) := .seq (.seq (.op .halt) (.op .halt)) (.op .halt)
example : (threeHalts.nodeCount, (normalize threeHalts).nodeCount) = (5, 7) := by decide

-- Two DAG nodes represent two occurrences of the same leaf.
private def shared : IndexedDAG 1 2 where
  node i := match i with
    | ⟨0, _⟩ => .leaf .halt
    | ⟨_ + 1, _⟩ => .branch ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩

example : CompilationSize.measure (Program.seq (.op (.inc true)) (.op (.inc true)))
    shared #[(), (), ()] (Machine.ofLiteral ⟨3⟩ 4 0) = ⟨3, 2, 3, 4⟩ := rfl
