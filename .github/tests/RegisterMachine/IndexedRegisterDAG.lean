module
import OpenTuring.RegisterMachine.DAG.Indexed
import OpenTuring.RegisterMachine.Tree.Checked
meta import OpenTuring.RegisterMachine.DAG.Indexed
meta import OpenTuring.RegisterMachine.Tree

namespace IndexedRegisterDAG

open OpenTuring.RegisterMachine

def shared : IndexedDAG 1 2 where
  node i := if h : i.val = 0 then .leaf .halt
    else .branch ⟨0, Nat.pos_of_ne_zero h⟩ ⟨0, Nat.pos_of_ne_zero h⟩

#guard shared.nodeCount == 2
#guard shared.leafCount 1 == 2
#guard shared.lookupUncached 1 0 == some ([false], .halt)
#guard shared.lookupUncached 1 1 == some ([true], .halt)
#guard shared.lookupUncached 1 2 == none

def cached : shared.CheckedCounts where
  atNode i := i.val + 1
  valid i := by
    have bound : i.val < 2 := i.isLt
    have cases : i = 0 ∨ i = 1 := by
      rcases show i.val = 0 ∨ i.val = 1 by omega with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases cases with rfl | rfl <;> rfl

#guard shared.lookup cached 1 1 == some ([true], .halt)

example : shared.lookup cached 1 1 = (shared.unfoldTree 1).nthSite 1 :=
  shared.lookup_eq_unfoldTree cached 1 1

example : shared.lookupUncached 1 1 = (shared.unfoldTree 1).nthSite 1 :=
  shared.lookupUncached_eq_unfoldTree 1 1

example : (ProgramTree.branch (.leaf (.halt : DAGPrim 1)) (.leaf .halt)).wellFormed = true := rfl

-- The automatic cache is executable, checked, and reusable by direct DAG resolution.
example : shared.countArray = #[1, 2] := by decide
example : (shared.prepare.toOption.map fun cache => cache.atNode 1) = some 2 := by decide
#guard (shared.prepare.toOption.bind fun cache =>
    (shared.instruction? cache 1 (fun _ => true) 0).map fun instruction =>
      match instruction with | .halt => true | _ => false) == some true
#guard (shared.checkCounts #[1, 3]).toOption.isNone

#guard (shared.prepare.toOption.bind fun cache =>
    (shared.checkProgram cache 1 (fun _ => true)).toOption.map fun checked =>
      match checked.program ⟨0, cache.positive shared 1⟩ with | .halt => true | _ => false) == some true

def unresolved : IndexedDAG 1 1 where
  node _ := .leaf (.inc 0)

-- An unresolved successor stays a compilation error, rather than becoming halt.
#guard (unresolved.prepare.toOption.map fun cache =>
    match unresolved.checkProgram cache 0 (fun _ => true) with
    | .error counters => counters == [0]
    | .ok _ => false) == some true

-- A single contextual leaf proof is reused by both branches. No per-PC decision
-- procedure is needed to obtain the same checked-program interface.
private theorem haltSubtree (prefixRev : List Bool) :
    shared.ResolvedSubtree cached 1 (fun _ => true) 0 prefixRev := by
  exact IndexedDAG.ResolvedSubtree.leaf shared rfl rfl

def compositional : shared.CheckedProgram cached 1 (fun _ => true) :=
  IndexedDAG.CheckedProgram.ofSubtree shared
    (IndexedDAG.ResolvedSubtree.branch shared rfl (haltSubtree [false]) (haltSubtree [true]))

#guard (match compositional.program ⟨0, by decide⟩ with | .halt => true | _ => false)
#guard (match compositional.program ⟨1, by decide⟩ with | .halt => true | _ => false)

-- Zero-depth continuation denotes the same self-loop in both representations.
def selfLoop : IndexedDAG 1 1 where
  node _ := .leaf (.continueTo 0)

#guard (selfLoop.prepare.toOption.bind fun cache =>
    (selfLoop.checkProgram cache 0 id).toOption.map fun checked =>
      match checked.program ⟨0, cache.positive selfLoop 0⟩ with
      | .jmp target => target.val == 0
      | _ => false) == some true

example : (selfLoop.unfoldTree 0).resolutionError? = none := by
  rw [IndexedDAG.unfoldTree]
  rfl

example (cache : selfLoop.CheckedCounts)
    (checked : selfLoop.CheckedProgram cache 0 id) :
    (selfLoop.unfoldTree 0).resolutionError? = none :=
  checked.unfold_resolved selfLoop

end IndexedRegisterDAG
