/- Adapted from the symbolic literal-prefix execution for the Berkeley-279 search tree. -/
module
public import Berkeley_279.Search.ArithmeticMacros
public import Berkeley_279.Search.EmitterSimulation
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Arithmetic
public import OpenTuring.Calculus.CGB2.Emitter.Arithmetic

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Berkeley_279.Search.ArithmeticTree
open FirstOrder FirstOrder.Language
open OpenTuring.RegisterMachine (ProgramTree)
open OpenTuring.RegisterMachine.ModelTree
open OpenTuring.Arithmetic.Model
open Berkeley_279.Search.TreeData

section
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- Follow the left-sibling jump inserted before a fused implication/increment. -/
theorem subExecA_skipLeft {n : Nat} {right : ProgramTree 9}
    {initial final : Fin 9 → A}
    (ran : SubExecA registerDAG (fun _ => .halt) A right initial .norm final) :
    SubExecA registerDAG (fun _ => .halt) A (.node n (.leaf .jmpSib) right) initial .norm final := by
  intro pref entry atNode located target exited
  obtain ⟨rightPC, rightLocated, _, _⟩ :=
    ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref atNode entry located
  have leftAt := (ProgramTree.subtree_append_node registerDAG (.leaf .jmpSib) right n pref atNode).1
  have leftLocated := (ProgramTree.locate_subtree_node registerDAG (.leaf .jmpSib) right n pref
    0 entry.val atNode located).1
  have jump : registerDAG.programWithFallback id (fun _ => .halt) entry = .jmp rightPC := by
    rw [ProgramTree.program_of_leaf registerDAG_wellFormed leftLocated leftAt]
    simp [ProgramTree.resolveSite, ProgramTree.resolveWith, rightLocated, rightPC.isLt]
  have first : ArithRMStep A registerProgram ⟨entry, initial⟩ ⟨rightPC, initial⟩ := by
    simp [ArithRMStep, registerProgram, jump]
  obtain ⟨a, b, reachFirst⟩ := arithRMStep_single_step hPA registerProgram first
  obtain ⟨k, c, d, reachRight⟩ := ran (pref ++ [true]) rightPC
    (ProgramTree.subtree_append_node registerDAG (.leaf .jmpSib) right n pref atNode).2 rightLocated target
    (by simpa only [ProgramTree.exitTarget, ProgramTree.afterPath_append_true] using exited)
  obtain ⟨e, f, reach⟩ := OpenTuring.Arithmetic.BetaTraces.trans hPA reachFirst reachRight
  exact ⟨addA A (ofNatA A 1) k, e, f, reach⟩
end
end Berkeley_279.Search.ArithmeticTree

namespace Berkeley_279.Source
open FirstOrder FirstOrder.Language OpenTuring.Arithmetic.Model

variable {A : Type} [L_arith.Structure A]

open OpenTuring.Calculus.CGB2.Emitter

variable (hPA : A ⊨ PA)
include hPA

omit hPA in
/-- The four exact syntax trees interpreted in the same arithmetic model as the search. -/
noncomputable def extraAxiomsA : OpenTuring.Calculus.CGB2.AxiomPrefix A :=
  ⟨[(Formula.expr axiom4).evalA (fun _ => zeroA A),
    (Formula.expr axiom3).evalA (fun _ => zeroA A),
    (Formula.expr axiom2).evalA (fun _ => zeroA A),
    (Formula.expr axiom1).evalA (fun _ => zeroA A)]⟩

theorem emitter_outputA (t w : A) :
    executeA operations ⟨t,w⟩ =
      ⟨(extraAxiomsA.prepend (pairC A) t w).1,
        (extraAxiomsA.prepend (pairC A) t w).2⟩ := by
  let ρ : Nat → A := fun i => if i = 0 then t else w
  have execution := symbolic_soundA hPA ρ operations initialSymbolic
  rw [symbolic_output] at execution
  simpa only [ρ, initialSymbolic, expectedSymbolic, Registers.evaluateA, Expr.evalA, ite_true,
    ite_eq_right (by decide : ¬ (1 : Nat) = 0), evalA_pairExpr hPA, extraAxiomsA, OpenTuring.Calculus.CGB2.AxiomPrefix.prepend,
    List.foldr_cons, List.foldr_nil,
    evalA_formula_independent hPA _ _ (fun _ => zeroA A)] using execution.symm

end Berkeley_279.Source

namespace Berkeley_279.Search.Emitter
open Berkeley_279.Search.TreeData (registerDAG registerDAG_wellFormed)
open OpenTuring.RegisterMachine.ModelTree
open OpenTuring.Calculus.CGB2.Emitter
open FirstOrder FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.RegisterMachine (ProgramTree)
open Berkeley_279.Search.ArithmeticTree

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
noncomputable def registersA (np a d h pl : A) (r : Registers A) : Fin 9 → A :=
  Berkeley_279.Search.registers np r.top r.stack a d h (zeroA A) (zeroA A) pl

theorem atom_runsA (atom : Atom) (np a d h pl : A) (r : Registers A) :
    SubExecA registerDAG (fun _ => .halt) A atom.tree (registersA np a d h pl r) .norm
      (registersA np a d h pl (executeA atom.operations r)) := by
  have increment (r : Registers A) :
      SubExecA registerDAG (fun _ => .halt) A (.leaf (.inc ⟨1, by decide⟩)) (registersA np a d h pl r) .norm
        (registersA np a d h pl (executeOpA .inc r)) := by
    have update :
        OpenTuring.Store.set (registersA np a d h pl r) ⟨1, by decide⟩ (succA A r.top) =
          registersA np a d h pl (executeOpA .inc r) :=
      OpenTuring.Calculus.CGB2.Registers.assembleTotal_set
        Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers
        .top ⟨np, r.top, r.stack, a, d, h, zeroA A, zeroA A, pl⟩ (succA A r.top)
    have top : registersA np a d h pl r ⟨1, by decide⟩ = r.top := rfl
    simpa only [top, update] using
      subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨1, by decide⟩ (registersA np a d h pl r)
  cases atom with
  | push => exact dagNd_59_runsA hPA np r.top r.stack a d h pl
  | imp => exact dagNd_75_runsA hPA np r.top r.stack a d h pl
  | inc => exact increment r
  | impInc =>
    exact subExecA_skipLeft hPA
      (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (dagNd_75_runsA hPA np r.top r.stack a d h pl)
        (increment (executeOpA .imp r)))

theorem parsed_runsA {tree : ProgramTree 9} {atoms : List Atom}
    (parsed : ProgramTree.tokenize recognize tree = some atoms)
    (np a d h pl : A) (r : Registers A) :
    SubExecA registerDAG (fun _ => .halt) A tree (registersA np a d h pl r) .norm
      (registersA np a d h pl (executeA (operations atoms) r)) := by
  apply ProgramTree.tokenize_induction (P := fun tree atoms => ∀ r : Registers A,
    SubExecA registerDAG (fun _ => .halt) A tree (registersA np a d h pl r) .norm
      (registersA np a d h pl (executeA (operations atoms) r))) recognize
      (fun {tree atom} found r => ?_) (fun {n left right xs ys} _ _ _ hl hr r => ?_) parsed r
  · rw [← recognize_sound found]
    simpa only [operations, List.flatMap_singleton] using atom_runsA hPA atom np a d h pl r
  · simpa only [operations, List.flatMap_append, executeA, List.foldl_append] using
      subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (hl r) (hr (executeA (operations xs) r))

theorem prefix_runsA (np t w a d h pl : A) :
    let E := Source.extraAxiomsA (A := A)
    SubExecA registerDAG (fun _ => .halt) A tree (Berkeley_279.Search.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (Berkeley_279.Search.registers np (E.prepend (pairC A) t w).1 (E.prepend (pairC A) t w).2
        a d h (zeroA A) (zeroA A) pl) := by
  have ran := parsed_runsA hPA tokens_parsed np a d h pl ⟨t,w⟩
  rw [tokens_binding, Source.emitter_outputA hPA] at ran
  exact ran

end Berkeley_279.Search.Emitter
