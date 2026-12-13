/- The subtree arithmetic is adapted from the Apache-2.0 ZF171 proof.
   The literal-prefix composition and token binding are specific to Berkeley-279. -/
module
public import Berkeley_279.Search.SubtreeSimulation
public import Berkeley_279.Source.Verified
open OpenTuring.Encoding.Pairing

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Berkeley_279.Search
open OpenTuring.Calculus.CGB2
open OpenTuring OpenTuring.RegisterMachine
open TreeData

/-- A left sibling jump skips the inserted guard and enters the right subtree. -/
theorem subExecNat_skipLeft {n : Nat} {right : ProgramTree 9}
    {initial final : Fin 9 → Nat}
    (ran : SubExecNat right initial .norm final) :
    SubExecNat (.node n (.leaf .jmpSib) right) initial .norm final := by
  intro pref entry atNode located target exited
  obtain ⟨rightPC, rightLocated, _, rightExit⟩ :=
    ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref atNode entry located
  have leftAt := (ProgramTree.subtree_append_node registerDAG (.leaf .jmpSib) right n pref atNode).1
  have leftLocated := (ProgramTree.locate_subtree_node registerDAG (.leaf .jmpSib) right n pref 0 entry.val
    atNode located).1
  have jump : registerDAG.programWithFallback id (fun _ => .halt) entry = .jmp rightPC := by
    rw [ProgramTree.program_of_leaf registerDAG_wellFormed leftLocated leftAt]
    simp [ProgramTree.resolveSite, ProgramTree.resolveWith, rightLocated, rightPC.isLt]
  have first : RMReachesPos ⟨entry,initial⟩ ⟨rightPC,initial⟩ :=
    rmReachesPos_step (by simp [RegisterMachine.step, jump])
  apply rmReachesPos_trans first
  apply ran (pref ++ [true]) rightPC
    (ProgramTree.subtree_append_node registerDAG (.leaf .jmpSib) right n pref atNode).2 rightLocated target
  simpa only [ProgramTree.exitTarget, ProgramTree.afterPath_append_true] using exited

namespace Emitter
open OpenTuring.Calculus.CGB2.Emitter

inductive Atom where
  | push | imp | inc | impInc
  deriving DecidableEq, Repr

def Atom.tree : Atom → ProgramTree 9
  | .push => registerNode_59
  | .imp => registerNode_75
  | .inc => registerNode_52
  | .impInc => .node 21 (.leaf .jmpSib) (.node 20 registerNode_75 registerNode_52)

def Atom.operations : Atom → List Op
  | .push => [.push]
  | .imp => [.imp]
  | .inc => [.inc]
  | .impInc => [.imp, .inc]

def recognize (tree : ProgramTree 9) : Option Atom :=
  [.push, .imp, .inc, .impInc].find? fun atom => decide (atom.tree = tree)

theorem recognize_sound {tree : ProgramTree 9} {atom : Atom}
    (found : recognize tree = some atom) : atom.tree = tree := by
  unfold recognize at found
  have matched := List.find?_some found
  exact of_decide_eq_true matched

def operations (atoms : List Atom) : List Op := atoms.flatMap Atom.operations

def registers (np a d h pl : Nat) (r : OpenTuring.Calculus.CGB2.Emitter.Registers Nat) : Fin 9 → Nat :=
  Berkeley_279.Search.registers np r.top r.stack a d h 0 0 pl

theorem atom_runs (atom : Atom) (np a d h pl : Nat) (r : OpenTuring.Calculus.CGB2.Emitter.Registers Nat) :
    SubExecNat atom.tree (registers np a d h pl r) .norm
      (registers np a d h pl (execute atom.operations r)) := by
  cases atom with
  | push => exact registerNode_59_runs np r.top r.stack a d h pl
  | imp => exact registerNode_75_runs np r.top r.stack a d h pl
  | inc => exact subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
  | impInc =>
    apply subExecNat_skipLeft
    exact subExecNat_nodeSeqNorm (registerNode_75_runs np r.top r.stack a d h pl)
      (subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _)))

theorem parsed_runs {tree : ProgramTree 9} {atoms : List Atom}
    (parsed : ProgramTree.tokenize recognize tree = some atoms)
    (np a d h pl : Nat) (r : OpenTuring.Calculus.CGB2.Emitter.Registers Nat) :
    SubExecNat tree (registers np a d h pl r) .norm
      (registers np a d h pl (execute (operations atoms) r)) := by
  apply ProgramTree.tokenize_induction (P := fun tree atoms => ∀ r : OpenTuring.Calculus.CGB2.Emitter.Registers Nat,
    SubExecNat tree (registers np a d h pl r) .norm
      (registers np a d h pl (execute (operations atoms) r))) recognize
      (fun {tree atom} found r => ?_) (fun {n left right xs ys} _ _ _ hl hr r => ?_) parsed r
  · rw [← recognize_sound found]
    simpa [operations] using atom_runs atom np a d h pl r
  · simpa only [operations, List.flatMap_append, execute, List.foldl_append] using
      subExecNat_nodeSeqNorm (hl r) (hr (execute (operations xs) r))

def tree : ProgramTree 9 :=
  ProgramTree.normalizeNop Native.Decoder.node176

def tokens : List Atom := (ProgramTree.tokenize recognize tree).getD []

theorem tokens_parsed : ProgramTree.tokenize recognize tree = some tokens := by
  decide +kernel

theorem tokens_binding : operations tokens = Source.operations := by
  decide +kernel

/-- All incoming values are arbitrary; the two scratch registers are zero. -/
theorem prefix_runs (np t w a d h pl : Nat) :
    SubExecNat tree (Berkeley_279.Search.registers np t w a d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np Source.axiom4.code
        (OpenTuring.Encoding.Pairing.Cantor.pair Source.axiom3.code
          (OpenTuring.Encoding.Pairing.Cantor.pair Source.axiom2.code
            (OpenTuring.Encoding.Pairing.Cantor.pair Source.axiom1.code
              (OpenTuring.Encoding.Pairing.Cantor.pair t w)))) a d h 0 0 pl) := by
  have ran := parsed_runs tokens_parsed np a d h pl ⟨t,w⟩
  rw [tokens_binding, Source.emitter_output] at ran
  exact ran

end Emitter
end Berkeley_279.Search
