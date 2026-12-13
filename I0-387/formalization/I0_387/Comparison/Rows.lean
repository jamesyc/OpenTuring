module
public import I0_387.Comparison.Mapping
public import OpenTuring.Verification.IndexedSuccessors
public meta import I0_387.Comparison.Discover

/-! Each source address has one observable physical representative. Raw
physical addresses enter the finite relation through incoming edges. -/

@[expose] public section
namespace I0_387.Comparison
open OpenTuring.RegisterMachine.Observable SourceControl
open OpenTuring.Verification

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
discover_relation

def record (i : Nat) : Nat := chunk (i / 64) >>> (126*(i%64))
def pairAt (i : Nat) : Nat × Nat :=
  let r := record i
  (r % 2^52, (r >>> 52) % 2^46)

def child (i side : Nat) := (record i >>> (98+14*side)) % 16384

def sourceCount : Nat := 15103

def edges (i : Nat) := successors sourceStep physicalStep (pairAt i)

def matchPair (i : Nat) (x : Nat × Nat) : Bool :=
  i < sourceCount && ((pairAt i).1 == x.1 && agrees x.2 (pairAt i).2)

def ok (i : Nat) : Bool :=
  IndexedSuccessors.checkRow (fun side => matchPair (child i side)) (edges i)

end I0_387.Comparison
