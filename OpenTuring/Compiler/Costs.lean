module
public import OpenTuring.Compiler.Program
public import OpenTuring.RegisterMachine.DAG.Indexed
public import OpenTuring.Machine.Packed

/-! Count artifacts at each compiler stage. A semantics-preserving pass need
not reduce any of these counts. Time and memory come from running the checker. -/
@[expose] public section
namespace OpenTuring.Compiler

/-- Operations and sequence nodes counted with multiplicity. -/
def Program.nodeCount {Reg : Type u} : Program Reg → Nat
  | .op _ => 1
  | .seq left right => left.nodeCount + right.nodeCount + 1

structure CompilationSize where
  structuredNodes : Nat
  storedDAGNodes : Nat
  decoderStates : Nat
  workingTMStates : Nat
  deriving Repr, DecidableEq

/-- Measure one compiled artifact. The decoder array has one entry for each
numbered decoder state. The graph count includes unused stored nodes, and the
TM count uses the packed working-state boundary. -/
def CompilationSize.measure (source : Program Reg) (graph : RegisterMachine.IndexedDAG r n)
    (decoderStates : Array State) (machine : Machine.Packed.Machine format) : CompilationSize :=
  ⟨source.nodeCount, graph.nodeCount, decoderStates.size, machine.workingStates⟩

end OpenTuring.Compiler
