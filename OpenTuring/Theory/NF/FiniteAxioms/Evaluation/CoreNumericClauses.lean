module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreEvaluationOperations
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.WindowAtoms
public import OpenTuring.Theory.NF.FiniteAxioms.CoreSatisfaction
public import OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.Semantics

/-! The pure membership clauses for a common bounded truth predicate.
The proof reads every literal atom at its fixed type assignment, evaluates
its actual internal term code, and applies the concrete typed certificate.
No clause law, witness choice or code standardness is assumed. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Supported.Tower.TypedOperations
open OpenTuring.SetTheory.Supported.Tower.TypedRelations
open OpenTuring.OmegaInterpretation (arithmeticTranslation lt_iff_mem)
open OpenTuring.Encoding.Pairing.Square
open ClauseBounds
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

noncomputable def evaluatedVariables (clause : CoreClause) (numbers : Fin 4 → N) : Fin 4 → V :=
  fun i => evalAt ladder top placement base (numbers i) (CoreTypedClauses.variableSorts clause i).val

theorem Window.core_meaning_iff (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (clause : CoreClause) (numbers : Fin 4 → N) (bounded : Below (.inl clause) numbers cutoff) :
    coreMeaning (Numerical.signature truth) numbers clause ↔
      CoreTypedClauses.meaning ladder top (levels placement base)
        (evaluatedVariables (ladder := ladder) (top := top) (placement := placement) (base := base) clause numbers) clause := by
  have single0 (a b : N) : evalAt ladder top placement base (Numerical.binaryValue 0 a b) 1 =
      singletonObject (level placement base 0) (evalAt ladder top placement base a 0) := window.eval_singleton a b 0
  have single1 (a b : N) : evalAt ladder top placement base (Numerical.binaryValue 0 a b) 2 =
      singletonObject (level placement base 1) (evalAt ladder top placement base a 1) := window.eval_singleton a b 1
  have unordered0 (a b : N) : evalAt ladder top placement base (Numerical.binaryValue 1 a b) 1 =
      unorderedObject ladder top (level placement base 0) (level placement base 1)
        (evalAt ladder top placement base a 0) (evalAt ladder top placement base b 0) := window.eval_unordered a b 0
  have pair0 (a b : N) : evalAt ladder top placement base
      (Numerical.binaryValue 1 (Numerical.binaryValue 0 a 0) (Numerical.binaryValue 1 a b)) 2 =
      orderedObject ladder top (level placement base 0) (level placement base 1) (level placement base 2)
        (evalAt ladder top placement base a 0) (evalAt ladder top placement base b 0) := window.eval_pair a b 0
  have pair1 (a b : N) : evalAt ladder top placement base
      (Numerical.binaryValue 1 (Numerical.binaryValue 0 a 0) (Numerical.binaryValue 1 a b)) 3 =
      orderedObject ladder top (level placement base 1) (level placement base 2) (level placement base 3)
        (evalAt ladder top placement base a 1) (evalAt ladder top placement base b 1) := window.eval_pair a b 1
  have pair2 (a b : N) : evalAt ladder top placement base
      (Numerical.binaryValue 1 (Numerical.binaryValue 0 a 0) (Numerical.binaryValue 1 a b)) 4 =
      orderedObject ladder top (level placement base 2) (level placement base 3) (level placement base 4)
        (evalAt ladder top placement base a 2) (evalAt ladder top placement base b 2) := window.eval_pair a b 2
  have projectionFirst0 (a b : N) : evalAt ladder top placement base (Numerical.binaryValue 13 a b) 0 =
      pairProjection ladder top true (level placement base 0) (level placement base 1) (level placement base 2)
        (evalAt ladder top placement base a 2) := window.eval_firstProjection a b 0
  have projectionSecond0 (a b : N) : evalAt ladder top placement base (Numerical.binaryValue 14 a b) 0 =
      pairProjection ladder top false (level placement base 0) (level placement base 1) (level placement base 2)
        (evalAt ladder top placement base a 2) := window.eval_secondProjection a b 0
  cases clause with
  | e1 =>
    have atom0 := window.equal_at (ladder := ladder) common (code numbers Syntax.x) (code numbers Syntax.x)
      (equal_bound bounded Syntax.x Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Numerical.atoms])) 0
    change (truth (Tags.oddCode (code numbers Syntax.x) (code numbers Syntax.x))) ↔ _
    rw [atom0]
    simp only [code_x]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
  | e2 =>
    have atom0 := window.equal_at (ladder := ladder) common (code numbers Syntax.x) (code numbers Syntax.y)
      (equal_bound bounded Syntax.x Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Numerical.atoms,Semiformula.neg])) 0
    have atom1 := window.equal_at (ladder := ladder) common (code numbers Syntax.x) (code numbers Syntax.p)
      (equal_bound bounded Syntax.x Syntax.p (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Numerical.atoms,Semiformula.neg])) 0
    have atom2 := window.equal_at (ladder := ladder) common (code numbers Syntax.y) (code numbers Syntax.p)
      (equal_bound bounded Syntax.y Syntax.p (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Numerical.atoms,Semiformula.neg])) 0
    change (((((truth (Tags.oddCode (code numbers Syntax.x) (code numbers Syntax.y))) ∧ (truth (Tags.oddCode (code numbers Syntax.x) (code numbers Syntax.p))))) → (truth (Tags.oddCode (code numbers Syntax.y) (code numbers Syntax.p))))) ↔ _
    rw [atom0,atom1,atom2]
    simp only [code_x,code_y,code_p]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
  | e3 =>
    have atom0 := window.equal_at (ladder := ladder) common (code numbers Syntax.x) (code numbers Syntax.y)
      (equal_bound bounded Syntax.x Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 0
    have atom1 := window.equal_at (ladder := ladder) common (code numbers Syntax.p) (code numbers Syntax.q)
      (equal_bound bounded Syntax.p Syntax.q (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 1
    have atom2 := window.member_at (ladder := ladder) common (code numbers Syntax.x) (code numbers Syntax.p)
      (member_bound bounded Syntax.x Syntax.p (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 0
    have atom3 := window.member_at (ladder := ladder) common (code numbers Syntax.y) (code numbers Syntax.q)
      (member_bound bounded Syntax.y Syntax.q (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 0
    change (((((truth (Tags.oddCode (code numbers Syntax.x) (code numbers Syntax.y))) ∧ (((truth (Tags.oddCode (code numbers Syntax.p) (code numbers Syntax.q))) ∧ (truth (Tags.evenCode (code numbers Syntax.x) (code numbers Syntax.p))))))) → (truth (Tags.evenCode (code numbers Syntax.y) (code numbers Syntax.q))))) ↔ _
    rw [atom0,atom1,atom2,atom3]
    simp only [code_x,code_y,code_p,code_q]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
  | e4a =>
    have atom0 := window.equal_at (ladder := ladder) common (code numbers Syntax.x) (code numbers Syntax.y)
      (equal_bound bounded Syntax.x Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Numerical.atoms,Semiformula.neg])) 0
    have atom1 := window.equal_at (ladder := ladder) common (code numbers (Syntax.single Syntax.x)) (code numbers (Syntax.single Syntax.y))
      (equal_bound bounded (Syntax.single Syntax.x) (Syntax.single Syntax.y) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Numerical.atoms,Semiformula.neg])) 1
    change (((truth (Tags.oddCode (code numbers Syntax.x) (code numbers Syntax.y))) → (truth (Tags.oddCode (code numbers (Syntax.single Syntax.x)) (code numbers (Syntax.single Syntax.y)))))) ↔ _
    rw [atom0,atom1]
    simp only [Syntax.single,code_binary,code_zero,code_x,code_y]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [single0]
  | e4b =>
    have atom0 := window.equal_at (ladder := ladder) common (code numbers Syntax.x) (code numbers Syntax.y)
      (equal_bound bounded Syntax.x Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Numerical.atoms,Semiformula.neg])) 0
    have atom1 := window.equal_at (ladder := ladder) common (code numbers Syntax.p) (code numbers Syntax.q)
      (equal_bound bounded Syntax.p Syntax.q (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Numerical.atoms,Semiformula.neg])) 0
    have atom2 := window.equal_at (ladder := ladder) common (code numbers (Syntax.unordered Syntax.x Syntax.p)) (code numbers (Syntax.unordered Syntax.y Syntax.q))
      (equal_bound bounded (Syntax.unordered Syntax.x Syntax.p) (Syntax.unordered Syntax.y Syntax.q) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Numerical.atoms,Semiformula.neg])) 1
    change (((((truth (Tags.oddCode (code numbers Syntax.x) (code numbers Syntax.y))) ∧ (truth (Tags.oddCode (code numbers Syntax.p) (code numbers Syntax.q))))) → (truth (Tags.oddCode (code numbers (Syntax.unordered Syntax.x Syntax.p)) (code numbers (Syntax.unordered Syntax.y Syntax.q)))))) ↔ _
    rw [atom0,atom1,atom2]
    simp only [Syntax.unordered,code_binary,code_x,code_y,code_p,code_q]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [unordered0]
  | m1 =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers (Syntax.f 12 Syntax.x Syntax.y)) (code numbers Syntax.x)
      (member_bound bounded (Syntax.f 12 Syntax.x Syntax.y) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 0
    have atom1 := window.member_at (ladder := ladder) common (code numbers (Syntax.f 12 Syntax.x Syntax.y)) (code numbers Syntax.y)
      (member_bound bounded (Syntax.f 12 Syntax.x Syntax.y) Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 0
    have atom2 := window.equal_at (ladder := ladder) common (code numbers Syntax.x) (code numbers Syntax.y)
      (equal_bound bounded Syntax.x Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 1
    change (((((truth (Tags.evenCode (code numbers (Syntax.f 12 Syntax.x Syntax.y)) (code numbers Syntax.x))) ↔ (truth (Tags.evenCode (code numbers (Syntax.f 12 Syntax.x Syntax.y)) (code numbers Syntax.y))))) → (truth (Tags.oddCode (code numbers Syntax.x) (code numbers Syntax.y))))) ↔ _
    rw [atom0,atom1,atom2]
    simp only [code_binary,code_x,code_y]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [window.eval_difference]
  | m2 =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers Syntax.y) (code numbers (Syntax.single Syntax.x))
      (member_bound bounded Syntax.y (Syntax.single Syntax.x) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 0
    have atom1 := window.equal_at (ladder := ladder) common (code numbers Syntax.y) (code numbers Syntax.x)
      (equal_bound bounded Syntax.y Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 0
    change (((truth (Tags.evenCode (code numbers Syntax.y) (code numbers (Syntax.single Syntax.x)))) ↔ (truth (Tags.oddCode (code numbers Syntax.y) (code numbers Syntax.x))))) ↔ _
    rw [atom0,atom1]
    simp only [Syntax.single,code_binary,code_zero,code_x,code_y]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [single0]
  | m3 =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers Syntax.p) (code numbers (Syntax.unordered Syntax.x Syntax.y))
      (member_bound bounded Syntax.p (Syntax.unordered Syntax.x Syntax.y) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 0
    have atom1 := window.equal_at (ladder := ladder) common (code numbers Syntax.p) (code numbers Syntax.x)
      (equal_bound bounded Syntax.p Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 0
    have atom2 := window.equal_at (ladder := ladder) common (code numbers Syntax.p) (code numbers Syntax.y)
      (equal_bound bounded Syntax.p Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 0
    change (((truth (Tags.evenCode (code numbers Syntax.p) (code numbers (Syntax.unordered Syntax.x Syntax.y)))) ↔ (((truth (Tags.oddCode (code numbers Syntax.p) (code numbers Syntax.x))) ∨ (truth (Tags.oddCode (code numbers Syntax.p) (code numbers Syntax.y))))))) ↔ _
    rw [atom0,atom1,atom2]
    simp only [Syntax.unordered,code_binary,code_x,code_y,code_p]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [unordered0]
  | m4 =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers Syntax.p) (code numbers (Syntax.f 2 Syntax.x Syntax.y))
      (member_bound bounded Syntax.p (Syntax.f 2 Syntax.x Syntax.y) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 0
    have atom1 := window.member_at (ladder := ladder) common (code numbers Syntax.p) (code numbers Syntax.x)
      (member_bound bounded Syntax.p Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 0
    have atom2 := window.member_at (ladder := ladder) common (code numbers Syntax.p) (code numbers Syntax.y)
      (member_bound bounded Syntax.p Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 0
    change (((truth (Tags.evenCode (code numbers Syntax.p) (code numbers (Syntax.f 2 Syntax.x Syntax.y)))) ↔ (((truth (Tags.evenCode (code numbers Syntax.p) (code numbers Syntax.x))) ∧ (truth (Tags.evenCode (code numbers Syntax.p) (code numbers Syntax.y))))))) ↔ _
    rw [atom0,atom1,atom2]
    simp only [code_binary,code_x,code_y,code_p]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [window.eval_intersection]
  | m5 =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers Syntax.y) (code numbers (Syntax.f 3 Syntax.x Syntax.z))
      (member_bound bounded Syntax.y (Syntax.f 3 Syntax.x Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg_eq,Semiformula.neg,LogicalConnective.iff])) 0
    have atom1 := window.member_at (ladder := ladder) common (code numbers Syntax.y) (code numbers Syntax.x)
      (member_bound bounded Syntax.y Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg_eq,Semiformula.neg,LogicalConnective.iff])) 0
    change (((truth (Tags.evenCode (code numbers Syntax.y) (code numbers (Syntax.f 3 Syntax.x Syntax.z)))) ↔ ((¬(truth (Tags.evenCode (code numbers Syntax.y) (code numbers Syntax.x))))))) ↔ _
    rw [atom0,atom1]
    simp only [code_binary,code_zero,code_x,code_y]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [window.eval_complement]
  | m6 =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers (Syntax.pair (Syntax.single Syntax.y) (Syntax.single Syntax.p))) (code numbers (Syntax.f 4 Syntax.x Syntax.z))
      (member_bound bounded (Syntax.pair (Syntax.single Syntax.y) (Syntax.single Syntax.p)) (Syntax.f 4 Syntax.x Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 3
    have atom1 := window.member_at (ladder := ladder) common (code numbers (Syntax.pair Syntax.y Syntax.p)) (code numbers Syntax.x)
      (member_bound bounded (Syntax.pair Syntax.y Syntax.p) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 2
    change (((truth (Tags.evenCode (code numbers (Syntax.pair (Syntax.single Syntax.y) (Syntax.single Syntax.p))) (code numbers (Syntax.f 4 Syntax.x Syntax.z)))) ↔ (truth (Tags.evenCode (code numbers (Syntax.pair Syntax.y Syntax.p)) (code numbers Syntax.x))))) ↔ _
    rw [atom0,atom1]
    simp only [Syntax.pair,Syntax.unordered,Syntax.single,code_binary,code_zero,code_x,code_y,code_p]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [pair1,single0,pair0,window.eval_singletonLift]
  | m7 =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers (Syntax.pair (Syntax.single (Syntax.single Syntax.y)) (Syntax.pair Syntax.p Syntax.q))) (code numbers (Syntax.f 5 Syntax.x Syntax.z))
      (member_bound bounded (Syntax.pair (Syntax.single (Syntax.single Syntax.y)) (Syntax.pair Syntax.p Syntax.q)) (Syntax.f 5 Syntax.x Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 4
    have atom1 := window.member_at (ladder := ladder) common (code numbers (Syntax.pair Syntax.y Syntax.q)) (code numbers Syntax.x)
      (member_bound bounded (Syntax.pair Syntax.y Syntax.q) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 2
    change (((truth (Tags.evenCode (code numbers (Syntax.pair (Syntax.single (Syntax.single Syntax.y)) (Syntax.pair Syntax.p Syntax.q))) (code numbers (Syntax.f 5 Syntax.x Syntax.z)))) ↔ (truth (Tags.evenCode (code numbers (Syntax.pair Syntax.y Syntax.q)) (code numbers Syntax.x))))) ↔ _
    rw [atom0,atom1]
    simp only [Syntax.pair,Syntax.unordered,Syntax.single,code_binary,code_zero,code_x,code_y,code_p,code_q]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [pair2,single1,single0,pair0,window.eval_tripleThird,tripleObject,prefixLevels_self]
    rfl
  | m8 =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers (Syntax.pair (Syntax.single (Syntax.single Syntax.y)) (Syntax.pair Syntax.p Syntax.q))) (code numbers (Syntax.f 6 Syntax.x Syntax.z))
      (member_bound bounded (Syntax.pair (Syntax.single (Syntax.single Syntax.y)) (Syntax.pair Syntax.p Syntax.q)) (Syntax.f 6 Syntax.x Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 4
    have atom1 := window.member_at (ladder := ladder) common (code numbers (Syntax.pair Syntax.y Syntax.p)) (code numbers Syntax.x)
      (member_bound bounded (Syntax.pair Syntax.y Syntax.p) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 2
    change (((truth (Tags.evenCode (code numbers (Syntax.pair (Syntax.single (Syntax.single Syntax.y)) (Syntax.pair Syntax.p Syntax.q))) (code numbers (Syntax.f 6 Syntax.x Syntax.z)))) ↔ (truth (Tags.evenCode (code numbers (Syntax.pair Syntax.y Syntax.p)) (code numbers Syntax.x))))) ↔ _
    rw [atom0,atom1]
    simp only [Syntax.pair,Syntax.unordered,Syntax.single,code_binary,code_zero,code_x,code_y,code_p,code_q]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [pair2,single1,single0,pair0,window.eval_tripleSecond,tripleObject,prefixLevels_self]
    rfl
  | m9a =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers Syntax.y) (code numbers (Syntax.f 7 Syntax.x Syntax.z))
      (member_bound bounded Syntax.y (Syntax.f 7 Syntax.x Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 2
    have atom1 := window.equal_at (ladder := ladder) common (code numbers Syntax.y) (code numbers (Syntax.pair (Syntax.first Syntax.y) (Syntax.f 14 Syntax.y Syntax.z)))
      (equal_bound bounded Syntax.y (Syntax.pair (Syntax.first Syntax.y) (Syntax.f 14 Syntax.y Syntax.z)) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 2
    have atom2 := window.member_at (ladder := ladder) common (code numbers (Syntax.f 14 Syntax.y Syntax.z)) (code numbers Syntax.x)
      (member_bound bounded (Syntax.f 14 Syntax.y Syntax.z) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 0
    change (((truth (Tags.evenCode (code numbers Syntax.y) (code numbers (Syntax.f 7 Syntax.x Syntax.z)))) → (((truth (Tags.oddCode (code numbers Syntax.y) (code numbers (Syntax.pair (Syntax.first Syntax.y) (Syntax.f 14 Syntax.y Syntax.z))))) ∧ (truth (Tags.evenCode (code numbers (Syntax.f 14 Syntax.y Syntax.z)) (code numbers Syntax.x))))))) ↔ _
    rw [atom0,atom1,atom2]
    simp only [Syntax.pair,Syntax.unordered,Syntax.single,Syntax.first,code_binary,code_zero,code_x,code_y]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [pair0,projectionFirst0,projectionSecond0,window.eval_verticalCylinder]
  | m9b =>
    have atom0 := window.equal_at (ladder := ladder) common (code numbers Syntax.y) (code numbers (Syntax.pair Syntax.p Syntax.q))
      (equal_bound bounded Syntax.y (Syntax.pair Syntax.p Syntax.q) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 2
    have atom1 := window.member_at (ladder := ladder) common (code numbers Syntax.q) (code numbers Syntax.x)
      (member_bound bounded Syntax.q Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 0
    have atom2 := window.member_at (ladder := ladder) common (code numbers Syntax.y) (code numbers (Syntax.f 7 Syntax.x Syntax.z))
      (member_bound bounded Syntax.y (Syntax.f 7 Syntax.x Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 2
    change (((((truth (Tags.oddCode (code numbers Syntax.y) (code numbers (Syntax.pair Syntax.p Syntax.q)))) ∧ (truth (Tags.evenCode (code numbers Syntax.q) (code numbers Syntax.x))))) → (truth (Tags.evenCode (code numbers Syntax.y) (code numbers (Syntax.f 7 Syntax.x Syntax.z)))))) ↔ _
    rw [atom0,atom1,atom2]
    simp only [Syntax.pair,Syntax.unordered,Syntax.single,code_binary,code_zero,code_x,code_y,code_p,code_q]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [pair0,window.eval_verticalCylinder]
  | m10a =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers Syntax.y) (code numbers (Syntax.f 8 Syntax.x Syntax.z))
      (member_bound bounded Syntax.y (Syntax.f 8 Syntax.x Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 0
    have atom1 := window.member_at (ladder := ladder) common (code numbers (Syntax.pair Syntax.p (Syntax.single Syntax.y))) (code numbers Syntax.x)
      (member_bound bounded (Syntax.pair Syntax.p (Syntax.single Syntax.y)) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 3
    change (((truth (Tags.evenCode (code numbers Syntax.y) (code numbers (Syntax.f 8 Syntax.x Syntax.z)))) → (truth (Tags.evenCode (code numbers (Syntax.pair Syntax.p (Syntax.single Syntax.y))) (code numbers Syntax.x))))) ↔ _
    rw [atom0,atom1]
    simp only [Syntax.pair,Syntax.unordered,Syntax.single,code_binary,code_zero,code_x,code_y,code_p]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [pair1,single0,window.eval_universalColumn]
  | m10b =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers (Syntax.pair (Syntax.f 16 Syntax.y Syntax.x) (Syntax.single Syntax.y))) (code numbers Syntax.x)
      (member_bound bounded (Syntax.pair (Syntax.f 16 Syntax.y Syntax.x) (Syntax.single Syntax.y)) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 3
    have atom1 := window.member_at (ladder := ladder) common (code numbers Syntax.y) (code numbers (Syntax.f 8 Syntax.x Syntax.z))
      (member_bound bounded Syntax.y (Syntax.f 8 Syntax.x Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 0
    change (((truth (Tags.evenCode (code numbers (Syntax.pair (Syntax.f 16 Syntax.y Syntax.x) (Syntax.single Syntax.y))) (code numbers Syntax.x))) → (truth (Tags.evenCode (code numbers Syntax.y) (code numbers (Syntax.f 8 Syntax.x Syntax.z)))))) ↔ _
    rw [atom0,atom1]
    simp only [Syntax.pair,Syntax.unordered,Syntax.single,code_binary,code_zero,code_x,code_y]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [pair1,single0,window.eval_universalFailure,window.eval_universalColumn]
  | m11 =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers (Syntax.pair Syntax.y Syntax.p)) (code numbers (Syntax.f 9 Syntax.x Syntax.z))
      (member_bound bounded (Syntax.pair Syntax.y Syntax.p) (Syntax.f 9 Syntax.x Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 2
    have atom1 := window.member_at (ladder := ladder) common (code numbers (Syntax.pair Syntax.p Syntax.y)) (code numbers Syntax.x)
      (member_bound bounded (Syntax.pair Syntax.p Syntax.y) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg,LogicalConnective.iff])) 2
    change (((truth (Tags.evenCode (code numbers (Syntax.pair Syntax.y Syntax.p)) (code numbers (Syntax.f 9 Syntax.x Syntax.z)))) ↔ (truth (Tags.evenCode (code numbers (Syntax.pair Syntax.p Syntax.y)) (code numbers Syntax.x))))) ↔ _
    rw [atom0,atom1]
    simp only [Syntax.pair,Syntax.unordered,Syntax.single,code_binary,code_zero,code_x,code_y,code_p]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [pair0,window.eval_converse]
  | m12a =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers Syntax.x) (code numbers (Syntax.f 10 Syntax.z Syntax.z))
      (member_bound bounded Syntax.x (Syntax.f 10 Syntax.z Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 1
    have atom1 := window.equal_at (ladder := ladder) common (code numbers Syntax.x) (code numbers (Syntax.single (Syntax.f 15 Syntax.x Syntax.z)))
      (equal_bound bounded Syntax.x (Syntax.single (Syntax.f 15 Syntax.x Syntax.z)) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 1
    change (((truth (Tags.evenCode (code numbers Syntax.x) (code numbers (Syntax.f 10 Syntax.z Syntax.z)))) → (truth (Tags.oddCode (code numbers Syntax.x) (code numbers (Syntax.single (Syntax.f 15 Syntax.x Syntax.z))))))) ↔ _
    rw [atom0,atom1]
    simp only [Syntax.single,code_binary,code_zero,code_x]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [single0,window.eval_singletonPreimage,window.eval_singletonClass]
  | m12b =>
    have atom0 := window.equal_at (ladder := ladder) common (code numbers Syntax.x) (code numbers (Syntax.single Syntax.y))
      (equal_bound bounded Syntax.x (Syntax.single Syntax.y) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 1
    have atom1 := window.member_at (ladder := ladder) common (code numbers Syntax.x) (code numbers (Syntax.f 10 Syntax.z Syntax.z))
      (member_bound bounded Syntax.x (Syntax.f 10 Syntax.z Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.eqAtom,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 1
    change (((truth (Tags.oddCode (code numbers Syntax.x) (code numbers (Syntax.single Syntax.y)))) → (truth (Tags.evenCode (code numbers Syntax.x) (code numbers (Syntax.f 10 Syntax.z Syntax.z)))))) ↔ _
    rw [atom0,atom1]
    simp only [Syntax.single,code_binary,code_zero,code_x,code_y]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [single0,window.eval_singletonClass]
  | m13a =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers (Syntax.pair Syntax.x Syntax.y)) (code numbers (Syntax.f 11 Syntax.z Syntax.z))
      (member_bound bounded (Syntax.pair Syntax.x Syntax.y) (Syntax.f 11 Syntax.z Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 3
    have atom1 := window.member_at (ladder := ladder) common (code numbers Syntax.p) (code numbers Syntax.x)
      (member_bound bounded Syntax.p Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 0
    have atom2 := window.member_at (ladder := ladder) common (code numbers Syntax.p) (code numbers Syntax.y)
      (member_bound bounded Syntax.p Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 0
    change (((((truth (Tags.evenCode (code numbers (Syntax.pair Syntax.x Syntax.y)) (code numbers (Syntax.f 11 Syntax.z Syntax.z)))) ∧ (truth (Tags.evenCode (code numbers Syntax.p) (code numbers Syntax.x))))) → (truth (Tags.evenCode (code numbers Syntax.p) (code numbers Syntax.y))))) ↔ _
    rw [atom0,atom1,atom2]
    simp only [Syntax.pair,Syntax.unordered,Syntax.single,code_binary,code_zero,code_x,code_y,code_p]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [pair1,window.eval_subsetRelation]
  | m13b =>
    have atom0 := window.member_at (ladder := ladder) common (code numbers (Syntax.f 17 Syntax.x Syntax.y)) (code numbers Syntax.x)
      (member_bound bounded (Syntax.f 17 Syntax.x Syntax.y) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 0
    have atom1 := window.member_at (ladder := ladder) common (code numbers (Syntax.f 17 Syntax.x Syntax.y)) (code numbers Syntax.y)
      (member_bound bounded (Syntax.f 17 Syntax.x Syntax.y) Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 0
    have atom2 := window.member_at (ladder := ladder) common (code numbers (Syntax.pair Syntax.x Syntax.y)) (code numbers (Syntax.f 11 Syntax.z Syntax.z))
      (member_bound bounded (Syntax.pair Syntax.x Syntax.y) (Syntax.f 11 Syntax.z Syntax.z) (by simp [Numerical.support,Syntax.body,Syntax.coreBody,Syntax.extraGuards,Syntax.memAtom,Numerical.atoms,Semiformula.neg])) 3
    change (((((truth (Tags.evenCode (code numbers (Syntax.f 17 Syntax.x Syntax.y)) (code numbers Syntax.x))) → (truth (Tags.evenCode (code numbers (Syntax.f 17 Syntax.x Syntax.y)) (code numbers Syntax.y))))) → (truth (Tags.evenCode (code numbers (Syntax.pair Syntax.x Syntax.y)) (code numbers (Syntax.f 11 Syntax.z Syntax.z)))))) ↔ _
    rw [atom0,atom1,atom2]
    simp only [Syntax.pair,Syntax.unordered,Syntax.single,code_binary,code_zero,code_x,code_y]
    dsimp only [CoreTypedClauses.meaning,evaluatedVariables,CoreTypedClauses.variableSorts,
      CoreTypedClauses.member,CoreTypedClauses.pair0,CoreTypedClauses.pair1,CoreTypedClauses.projection,levels]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Fin.coe_ofNat_eq_mod]
    simp only [pair1,window.eval_relativeDifference,window.eval_subsetRelation]

theorem Window.core_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (clause : CoreClause) (numbers : Fin 4 → N) (bounded : Below (.inl clause) numbers cutoff) :
    coreMeaning (Numerical.signature truth) numbers clause := by
  apply (window.core_meaning_iff common clause numbers bounded).mpr
  apply CoreTypedClauses.meaning_holds ladder top window.slice clause
  intro i
  exact window.eval_typed (numbers i) (CoreTypedClauses.variableSorts clause i)

theorem Window.core_body (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (clause : CoreClause) (numbers : Fin 4 → N) (bounded : Below (.inl clause) numbers cutoff) :
    @Semiformula.Evalb language N 4 (structureOf (Numerical.signature truth)) numbers (Syntax.coreBody clause) :=
  (coreBody_eval (Numerical.signature truth) clause numbers).mpr (window.core_meaning common clause numbers bounded)

theorem Window.core_satisfied (window : Window top placement base)
    {cutoff : N} {truthSet : V}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) (FiniteSatisfaction.truthPredicate truthSet)) (clause : CoreClause) :
    FiniteSatisfaction.ClauseSatisfied (.inl clause) truthSet cutoff.val := by
  intro numbers bounded
  apply window.core_body common clause numbers
  intro atom included
  exact (lt_iff_mem _ cutoff).mpr (bounded atom included)

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
