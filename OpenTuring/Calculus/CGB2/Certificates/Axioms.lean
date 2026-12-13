/- Bounded graphs for the exact Cryptids CProofArith certificate constructors. -/
module
public import OpenTuring.Calculus.CGB2.Certificates.Formula
public import Mathlib.Tactic.FinCases

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

namespace OpenTuring.Calculus.CGB2.Certificates.Formula
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def ax16Graph : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “z a d h. ∃ x1 <⁺ z, !nodeGraph x1 5 a h ∧
    ∃ x2 <⁺ z, !nodeGraph x2 4 x1 2 ∧
    ∃ x3 <⁺ z, !nodeGraph x3 4 x2 d ∧
    ∃ x4 <⁺ z, !nodeGraph x4 5 x3 h ∧
    ∃ x5 <⁺ z, !nodeGraph x5 5 d h ∧
    ∃ x6 <⁺ z, !nodeGraph x6 4 x5 2 ∧
    ∃ x7 <⁺ z, !nodeGraph x7 4 x6 a ∧
    !nodeGraph z 4 x4 x7”

noncomputable def ax16 (a d h : V) : V :=
  let x1 := node 5 a h
  let x2 := node 4 x1 2
  let x3 := node 4 x2 d
  let x4 := node 5 x3 h
  let x5 := node 5 d h
  let x6 := node 4 x5 2
  let x7 := node 4 x6 a
  node 4 x4 x7

lemma ax16Graph_eval (z a d h : V) : ax16Graph.val.Evalb ![z,a,d,h] ↔ z = ax16 a d h := by
  simp [ax16Graph, nodeGraph_eval_vector, val_numeral_empty, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def]
  constructor
  · intro checked
    exact checked.2.2.2.2.2.2.2
  · rintro rfl
    let x1 := node 5 a h
    let x2 := node 4 x1 2
    let x3 := node 4 x2 d
    let x4 := node 5 x3 h
    let x5 := node 5 d h
    let x6 := node 4 x5 2
    let x7 := node 4 x6 a
    exact ⟨le_trans (node_left_le 4 x1 2) (le_trans (node_left_le 4 x2 d) (le_trans (node_left_le 5 x3 h) ((node_left_le 4 x4 x7)))),
      le_trans (node_left_le 4 x2 d) (le_trans (node_left_le 5 x3 h) ((node_left_le 4 x4 x7))),
      le_trans (node_left_le 5 x3 h) ((node_left_le 4 x4 x7)),
      (node_left_le 4 x4 x7),
      le_trans (node_left_le 4 x5 2) (le_trans (node_left_le 4 x6 a) ((node_right_le 4 x4 x7))),
      le_trans (node_left_le 4 x6 a) ((node_right_le 4 x4 x7)),
      (node_right_le 4 x4 x7), rfl⟩


lemma ax16Graph_eval_vector (v : Fin 4 → V) :
    ax16Graph.val.Eval v Empty.elim ↔ v 0 = ax16 (v 1) (v 2) (v 3) := by
  have vector : v = ![v 0, v 1, v 2, v 3] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [vector]
  exact ax16Graph_eval _ _ _ _

def ax2Graph : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma “z d h. ∃ x1 <⁺ z, !nodeGraph x1 7 d h ∧
    ∃ x2 <⁺ z, !nodeGraph x2 5 x1 h ∧
    !nodeGraph z 4 x2 2”

noncomputable def ax2 (d h : V) : V :=
  let x1 := node 7 d h
  let x2 := node 5 x1 h
  node 4 x2 2

lemma ax2Graph_eval (z d h : V) : ax2Graph.val.Evalb ![z,d,h] ↔ z = ax2 d h := by
  simp [ax2Graph, nodeGraph_eval_vector, val_numeral_empty, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def]
  constructor
  · intro checked
    exact checked.2.2
  · rintro rfl
    let x1 := node 7 d h
    let x2 := node 5 x1 h
    exact ⟨le_trans (node_left_le 5 x1 h) ((node_left_le 4 x2 2)),
      (node_left_le 4 x2 2), rfl⟩


lemma ax2Graph_eval_vector (v : Fin 3 → V) :
    ax2Graph.val.Eval v Empty.elim ↔ v 0 = ax2 (v 1) (v 2) := by
  have vector : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [vector]
  exact ax2Graph_eval _ _ _

def ax5Graph : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “z a d h. ∃ x1 <⁺ z, !nodeGraph x1 5 h a ∧
    ∃ x2 <⁺ z, !nodeGraph x2 5 x1 d ∧
    ∃ x3 <⁺ z, !nodeGraph x3 5 h d ∧
    ∃ x4 <⁺ z, !nodeGraph x4 5 x3 a ∧
    !nodeGraph z 4 x2 x4”

noncomputable def ax5 (a d h : V) : V :=
  let x1 := node 5 h a
  let x2 := node 5 x1 d
  let x3 := node 5 h d
  let x4 := node 5 x3 a
  node 4 x2 x4

lemma ax5Graph_eval (z a d h : V) : ax5Graph.val.Evalb ![z,a,d,h] ↔ z = ax5 a d h := by
  simp [ax5Graph, nodeGraph_eval_vector, val_numeral_empty, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def]
  constructor
  · intro checked
    exact checked.2.2.2.2
  · rintro rfl
    let x1 := node 5 h a
    let x2 := node 5 x1 d
    let x3 := node 5 h d
    let x4 := node 5 x3 a
    exact ⟨le_trans (node_left_le 5 x1 d) ((node_left_le 4 x2 x4)),
      (node_left_le 4 x2 x4),
      le_trans (node_left_le 5 x3 a) ((node_right_le 4 x2 x4)),
      (node_right_le 4 x2 x4), rfl⟩


lemma ax5Graph_eval_vector (v : Fin 4 → V) :
    ax5Graph.val.Eval v Empty.elim ↔ v 0 = ax5 (v 1) (v 2) (v 3) := by
  have vector : v = ![v 0, v 1, v 2, v 3] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [vector]
  exact ax5Graph_eval _ _ _ _

def ax7Graph : 𝚺ᴬ₀.Semisentence 5 :=
  .mkSigma “z a d h u. ∃ x1 <⁺ z, !nodeGraph x1 4 a u ∧
    ∃ x2 <⁺ z, !nodeGraph x2 4 x1 d ∧
    ∃ x3 <⁺ z, !nodeGraph x3 4 d a ∧
    ∃ x4 <⁺ z, !nodeGraph x4 4 h a ∧
    ∃ x5 <⁺ z, !nodeGraph x5 4 x3 x4 ∧
    !nodeGraph z 4 x2 x5”

noncomputable def ax7 (a d h u : V) : V :=
  let x1 := node 4 a u
  let x2 := node 4 x1 d
  let x3 := node 4 d a
  let x4 := node 4 h a
  let x5 := node 4 x3 x4
  node 4 x2 x5

lemma ax7Graph_eval (z a d h u : V) : ax7Graph.val.Evalb ![z,a,d,h,u] ↔ z = ax7 a d h u := by
  simp [ax7Graph, nodeGraph_eval_vector, val_numeral_empty, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def]
  constructor
  · intro checked
    exact checked.2.2.2.2.2
  · rintro rfl
    let x1 := node 4 a u
    let x2 := node 4 x1 d
    let x3 := node 4 d a
    let x4 := node 4 h a
    let x5 := node 4 x3 x4
    exact ⟨le_trans (node_left_le 4 x1 d) ((node_left_le 4 x2 x5)),
      (node_left_le 4 x2 x5),
      le_trans (node_left_le 4 x3 x4) ((node_right_le 4 x2 x5)),
      le_trans (node_right_le 4 x3 x4) ((node_right_le 4 x2 x5)),
      (node_right_le 4 x2 x5), rfl⟩


lemma ax7Graph_eval_vector (v : Fin 5 → V) :
    ax7Graph.val.Eval v Empty.elim ↔ v 0 = ax7 (v 1) (v 2) (v 3) (v 4) := by
  have vector : v = ![v 0, v 1, v 2, v 3, v 4] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [vector]
  exact ax7Graph_eval _ _ _ _ _

def vacantMembershipGraph : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “z a d h. ∃ x1 <⁺ z, !nodeGraph x1 6 d h ∧
    ∃ x2 <⁺ z, !nodeGraph x2 5 x1 a ∧
    !nodeGraph z 4 x1 x2”

noncomputable def vacantMembership (a d h : V) : V :=
  let x1 := node 6 d h
  let x2 := node 5 x1 a
  node 4 x1 x2

lemma vacantMembershipGraph_eval (z a d h : V) : vacantMembershipGraph.val.Evalb ![z,a,d,h] ↔ z = vacantMembership a d h := by
  simp [vacantMembershipGraph, nodeGraph_eval_vector, val_numeral_empty, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def]
  constructor
  · intro checked
    exact checked.2.2
  · rintro rfl
    let x1 := node 6 d h
    let x2 := node 5 x1 a
    exact ⟨(node_left_le 4 x1 x2),
      (node_right_le 4 x1 x2), rfl⟩


lemma vacantMembershipGraph_eval_vector (v : Fin 4 → V) :
    vacantMembershipGraph.val.Eval v Empty.elim ↔ v 0 = vacantMembership (v 1) (v 2) (v 3) := by
  have vector : v = ![v 0, v 1, v 2, v 3] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [vector]
  exact vacantMembershipGraph_eval _ _ _ _

def extensionalityClauseGraph : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “z a d h. ∃ x1 <⁺ z, !nodeGraph x1 6 a h ∧
    ∃ x2 <⁺ z, !nodeGraph x2 6 a d ∧
    ∃ x3 <⁺ z, !nodeGraph x3 4 x1 x2 ∧
    ∃ x4 <⁺ z, !nodeGraph x4 5 x3 a ∧
    ∃ x5 <⁺ z, !nodeGraph x5 6 h a ∧
    ∃ x6 <⁺ z, !nodeGraph x6 6 d a ∧
    ∃ x7 <⁺ z, !nodeGraph x7 4 x5 x6 ∧
    ∃ x8 <⁺ z, !nodeGraph x8 5 x7 a ∧
    ∃ x9 <⁺ z, !nodeGraph x9 4 x8 2 ∧
    ∃ x10 <⁺ z, !nodeGraph x10 4 x4 x9 ∧
    ∃ x11 <⁺ z, !nodeGraph x11 7 d h ∧
    !nodeGraph z 4 x10 x11”

noncomputable def extensionalityClause (a d h : V) : V :=
  let x1 := node 6 a h
  let x2 := node 6 a d
  let x3 := node 4 x1 x2
  let x4 := node 5 x3 a
  let x5 := node 6 h a
  let x6 := node 6 d a
  let x7 := node 4 x5 x6
  let x8 := node 5 x7 a
  let x9 := node 4 x8 2
  let x10 := node 4 x4 x9
  let x11 := node 7 d h
  node 4 x10 x11

lemma extensionalityClauseGraph_eval (z a d h : V) : extensionalityClauseGraph.val.Evalb ![z,a,d,h] ↔ z = extensionalityClause a d h := by
  simp [extensionalityClauseGraph, nodeGraph_eval_vector, val_numeral_empty, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def]
  constructor
  · intro checked
    exact checked.2.2.2.2.2.2.2.2.2.2.2
  · rintro rfl
    let x1 := node 6 a h
    let x2 := node 6 a d
    let x3 := node 4 x1 x2
    let x4 := node 5 x3 a
    let x5 := node 6 h a
    let x6 := node 6 d a
    let x7 := node 4 x5 x6
    let x8 := node 5 x7 a
    let x9 := node 4 x8 2
    let x10 := node 4 x4 x9
    let x11 := node 7 d h
    exact ⟨le_trans (node_left_le 4 x1 x2) (le_trans (node_left_le 5 x3 a) (le_trans (node_left_le 4 x4 x9) ((node_left_le 4 x10 x11)))),
      le_trans (node_right_le 4 x1 x2) (le_trans (node_left_le 5 x3 a) (le_trans (node_left_le 4 x4 x9) ((node_left_le 4 x10 x11)))),
      le_trans (node_left_le 5 x3 a) (le_trans (node_left_le 4 x4 x9) ((node_left_le 4 x10 x11))),
      le_trans (node_left_le 4 x4 x9) ((node_left_le 4 x10 x11)),
      le_trans (node_left_le 4 x5 x6) (le_trans (node_left_le 5 x7 a) (le_trans (node_left_le 4 x8 2) (le_trans (node_right_le 4 x4 x9) ((node_left_le 4 x10 x11))))),
      le_trans (node_right_le 4 x5 x6) (le_trans (node_left_le 5 x7 a) (le_trans (node_left_le 4 x8 2) (le_trans (node_right_le 4 x4 x9) ((node_left_le 4 x10 x11))))),
      le_trans (node_left_le 5 x7 a) (le_trans (node_left_le 4 x8 2) (le_trans (node_right_le 4 x4 x9) ((node_left_le 4 x10 x11)))),
      le_trans (node_left_le 4 x8 2) (le_trans (node_right_le 4 x4 x9) ((node_left_le 4 x10 x11))),
      le_trans (node_right_le 4 x4 x9) ((node_left_le 4 x10 x11)),
      (node_left_le 4 x10 x11),
      (node_right_le 4 x10 x11), rfl⟩


lemma extensionalityClauseGraph_eval_vector (v : Fin 4 → V) :
    extensionalityClauseGraph.val.Eval v Empty.elim ↔ v 0 = extensionalityClause (v 1) (v 2) (v 3) := by
  have vector : v = ![v 0, v 1, v 2, v 3] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [vector]
  exact extensionalityClauseGraph_eval _ _ _ _

def hullBaseGraph : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma “z a h. ∃ x1 <⁺ z, !nodeGraph x1 6 a h ∧
    ∃ x2 <⁺ z, !nodeGraph x2 4 a x1 ∧
    ∃ x3 <⁺ z, !nodeGraph x3 5 x2 h ∧
    ∃ x4 <⁺ z, !nodeGraph x4 4 x3 2 ∧
    ∃ x5 <⁺ z, !nodeGraph x5 4 a x4 ∧
    !nodeGraph z 5 x5 h”

noncomputable def hullBase (a h : V) : V :=
  let x1 := node 6 a h
  let x2 := node 4 a x1
  let x3 := node 5 x2 h
  let x4 := node 4 x3 2
  let x5 := node 4 a x4
  node 5 x5 h

lemma hullBaseGraph_eval (z a h : V) : hullBaseGraph.val.Evalb ![z,a,h] ↔ z = hullBase a h := by
  simp [hullBaseGraph, nodeGraph_eval_vector, val_numeral_empty, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def]
  constructor
  · intro checked
    exact checked.2.2.2.2.2
  · rintro rfl
    let x1 := node 6 a h
    let x2 := node 4 a x1
    let x3 := node 5 x2 h
    let x4 := node 4 x3 2
    let x5 := node 4 a x4
    exact ⟨le_trans (node_right_le 4 a x1) (le_trans (node_left_le 5 x2 h) (le_trans (node_left_le 4 x3 2) (le_trans (node_right_le 4 a x4) ((node_left_le 5 x5 h))))),
      le_trans (node_left_le 5 x2 h) (le_trans (node_left_le 4 x3 2) (le_trans (node_right_le 4 a x4) ((node_left_le 5 x5 h)))),
      le_trans (node_left_le 4 x3 2) (le_trans (node_right_le 4 a x4) ((node_left_le 5 x5 h))),
      le_trans (node_right_le 4 a x4) ((node_left_le 5 x5 h)),
      (node_left_le 5 x5 h), rfl⟩


lemma hullBaseGraph_eval_vector (v : Fin 3 → V) :
    hullBaseGraph.val.Eval v Empty.elim ↔ v 0 = hullBase (v 1) (v 2) := by
  have vector : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [vector]
  exact hullBaseGraph_eval _ _ _

def subsetClauseGraph : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “z a d h. ∃ x1 <⁺ z, !nodeGraph x1 6 h a ∧
    ∃ x2 <⁺ z, !nodeGraph x2 6 d a ∧
    ∃ x3 <⁺ z, !nodeGraph x3 4 x1 x2 ∧
    !nodeGraph z 5 x3 a”

noncomputable def subsetClause (a d h : V) : V :=
  let x1 := node 6 h a
  let x2 := node 6 d a
  let x3 := node 4 x1 x2
  node 5 x3 a

lemma subsetClauseGraph_eval (z a d h : V) : subsetClauseGraph.val.Evalb ![z,a,d,h] ↔ z = subsetClause a d h := by
  simp [subsetClauseGraph, nodeGraph_eval_vector, val_numeral_empty, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def]
  constructor
  · intro checked
    exact checked.2.2.2
  · rintro rfl
    let x1 := node 6 h a
    let x2 := node 6 d a
    let x3 := node 4 x1 x2
    exact ⟨le_trans (node_left_le 4 x1 x2) ((node_left_le 5 x3 a)),
      le_trans (node_right_le 4 x1 x2) ((node_left_le 5 x3 a)),
      (node_left_le 5 x3 a), rfl⟩


lemma subsetClauseGraph_eval_vector (v : Fin 4 → V) :
    subsetClauseGraph.val.Eval v Empty.elim ↔ v 0 = subsetClause (v 1) (v 2) (v 3) := by
  have vector : v = ![v 0, v 1, v 2, v 3] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [vector]
  exact subsetClauseGraph_eval _ _ _ _

def hullStepGraph : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “z a d h. ∃ x1 <⁺ z, !subsetClauseGraph x1 a d h ∧
    ∃ x2 <⁺ z, !hullBaseGraph x2 a h ∧
    ∃ x3 <⁺ z, !nodeGraph x3 4 x1 x2 ∧
    ∃ x4 <⁺ z, !nodeGraph x4 5 x3 d ∧
    ∃ x5 <⁺ z, !nodeGraph x5 4 x4 2 ∧
    ∃ x6 <⁺ z, !nodeGraph x6 4 a x5 ∧
    !nodeGraph z 5 x6 d”

noncomputable def hullStep (a d h : V) : V :=
  let x1 := subsetClause a d h
  let x2 := hullBase a h
  let x3 := node 4 x1 x2
  let x4 := node 5 x3 d
  let x5 := node 4 x4 2
  let x6 := node 4 a x5
  node 5 x6 d

lemma hullStepGraph_eval (z a d h : V) : hullStepGraph.val.Evalb ![z,a,d,h] ↔ z = hullStep a d h := by
  simp [hullStepGraph, nodeGraph_eval_vector, hullBaseGraph_eval_vector, subsetClauseGraph_eval_vector, val_numeral_empty, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def]
  constructor
  · intro checked
    exact checked.2.2.2.2.2.2
  · rintro rfl
    let x1 := subsetClause a d h
    let x2 := hullBase a h
    let x3 := node 4 x1 x2
    let x4 := node 5 x3 d
    let x5 := node 4 x4 2
    let x6 := node 4 a x5
    exact ⟨le_trans (node_left_le 4 x1 x2) (le_trans (node_left_le 5 x3 d) (le_trans (node_left_le 4 x4 2) (le_trans (node_right_le 4 a x5) ((node_left_le 5 x6 d))))),
      le_trans (node_right_le 4 x1 x2) (le_trans (node_left_le 5 x3 d) (le_trans (node_left_le 4 x4 2) (le_trans (node_right_le 4 a x5) ((node_left_le 5 x6 d))))),
      le_trans (node_left_le 5 x3 d) (le_trans (node_left_le 4 x4 2) (le_trans (node_right_le 4 a x5) ((node_left_le 5 x6 d)))),
      le_trans (node_left_le 4 x4 2) (le_trans (node_right_le 4 a x5) ((node_left_le 5 x6 d))),
      le_trans (node_right_le 4 a x5) ((node_left_le 5 x6 d)),
      (node_left_le 5 x6 d), rfl⟩


lemma hullStepGraph_eval_vector (v : Fin 4 → V) :
    hullStepGraph.val.Eval v Empty.elim ↔ v 0 = hullStep (v 1) (v 2) (v 3) := by
  have vector : v = ![v 0, v 1, v 2, v 3] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [vector]
  exact hullStepGraph_eval _ _ _ _

def hullPremiseGraph : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “z a d h. ∃ x1 <⁺ z, !hullStepGraph x1 a d h ∧
    ∃ x2 <⁺ z, !nodeGraph x2 6 a h ∧
    ∃ x3 <⁺ z, !nodeGraph x3 4 x1 x2 ∧
    !nodeGraph z 5 x3 h”

noncomputable def hullPremise (a d h : V) : V :=
  let x1 := hullStep a d h
  let x2 := node 6 a h
  let x3 := node 4 x1 x2
  node 5 x3 h

lemma hullPremiseGraph_eval (z a d h : V) : hullPremiseGraph.val.Evalb ![z,a,d,h] ↔ z = hullPremise a d h := by
  simp [hullPremiseGraph, nodeGraph_eval_vector, hullStepGraph_eval_vector, val_numeral_empty, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def]
  constructor
  · intro checked
    exact checked.2.2.2
  · rintro rfl
    let x1 := hullStep a d h
    let x2 := node 6 a h
    let x3 := node 4 x1 x2
    exact ⟨le_trans (node_left_le 4 x1 x2) ((node_left_le 5 x3 h)),
      le_trans (node_right_le 4 x1 x2) ((node_left_le 5 x3 h)),
      (node_left_le 5 x3 h), rfl⟩


lemma hullPremiseGraph_eval_vector (v : Fin 4 → V) :
    hullPremiseGraph.val.Eval v Empty.elim ↔ v 0 = hullPremise (v 1) (v 2) (v 3) := by
  have vector : v = ![v 0, v 1, v 2, v 3] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [vector]
  exact hullPremiseGraph_eval _ _ _ _

def hullCoreGraph : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “z a d h. ∃ x1 <⁺ z, !hullBaseGraph x1 a h ∧
    ∃ x2 <⁺ z, !hullPremiseGraph x2 a d h ∧
    ∃ x3 <⁺ z, !nodeGraph x3 4 x2 2 ∧
    ∃ x4 <⁺ z, !nodeGraph x4 4 x1 x3 ∧
    !nodeGraph z 5 x4 a”

noncomputable def hullCore (a d h : V) : V :=
  let x1 := hullBase a h
  let x2 := hullPremise a d h
  let x3 := node 4 x2 2
  let x4 := node 4 x1 x3
  node 5 x4 a

lemma hullCoreGraph_eval (z a d h : V) : hullCoreGraph.val.Evalb ![z,a,d,h] ↔ z = hullCore a d h := by
  simp [hullCoreGraph, nodeGraph_eval_vector, hullBaseGraph_eval_vector, hullPremiseGraph_eval_vector, val_numeral_empty, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def]
  constructor
  · intro checked
    exact checked.2.2.2.2
  · rintro rfl
    let x1 := hullBase a h
    let x2 := hullPremise a d h
    let x3 := node 4 x2 2
    let x4 := node 4 x1 x3
    exact ⟨le_trans (node_left_le 4 x1 x3) ((node_left_le 5 x4 a)),
      le_trans (node_left_le 4 x2 2) (le_trans (node_right_le 4 x1 x3) ((node_left_le 5 x4 a))),
      le_trans (node_right_le 4 x1 x3) ((node_left_le 5 x4 a)),
      (node_left_le 5 x4 a), rfl⟩


lemma hullCoreGraph_eval_vector (v : Fin 4 → V) :
    hullCoreGraph.val.Eval v Empty.elim ↔ v 0 = hullCore (v 1) (v 2) (v 3) := by
  have vector : v = ![v 0, v 1, v 2, v 3] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [vector]
  exact hullCoreGraph_eval _ _ _ _

def axGGraph : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “z a d h. ∃ x1 <⁺ z, !vacantMembershipGraph x1 a d h ∧
    ∃ x2 <⁺ z, !extensionalityClauseGraph x2 a d h ∧
    ∃ x3 <⁺ z, !hullCoreGraph x3 a d h ∧
    ∃ x4 <⁺ z, !nodeGraph x4 4 x2 x3 ∧
    ∃ x5 <⁺ z, !nodeGraph x5 4 x1 x4 ∧
    !nodeGraph z 4 x5 2”

noncomputable def axG (a d h : V) : V :=
  let x1 := vacantMembership a d h
  let x2 := extensionalityClause a d h
  let x3 := hullCore a d h
  let x4 := node 4 x2 x3
  let x5 := node 4 x1 x4
  node 4 x5 2

lemma axGGraph_eval (z a d h : V) : axGGraph.val.Evalb ![z,a,d,h] ↔ z = axG a d h := by
  simp [axGGraph, nodeGraph_eval_vector, extensionalityClauseGraph_eval_vector, hullCoreGraph_eval_vector, vacantMembershipGraph_eval_vector, val_numeral_empty, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def]
  constructor
  · intro checked
    exact checked.2.2.2.2.2
  · rintro rfl
    let x1 := vacantMembership a d h
    let x2 := extensionalityClause a d h
    let x3 := hullCore a d h
    let x4 := node 4 x2 x3
    let x5 := node 4 x1 x4
    exact ⟨le_trans (node_left_le 4 x1 x4) ((node_left_le 4 x5 2)),
      le_trans (node_left_le 4 x2 x3) (le_trans (node_right_le 4 x1 x4) ((node_left_le 4 x5 2))),
      le_trans (node_right_le 4 x2 x3) (le_trans (node_right_le 4 x1 x4) ((node_left_le 4 x5 2))),
      le_trans (node_right_le 4 x1 x4) ((node_left_le 4 x5 2)),
      (node_left_le 4 x5 2), rfl⟩


lemma axGGraph_eval_vector (v : Fin 4 → V) :
    axGGraph.val.Eval v Empty.elim ↔ v 0 = axG (v 1) (v 2) (v 3) := by
  have vector : v = ![v 0, v 1, v 2, v 3] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [vector]
  exact axGGraph_eval _ _ _ _

end OpenTuring.Calculus.CGB2.Certificates.Formula
