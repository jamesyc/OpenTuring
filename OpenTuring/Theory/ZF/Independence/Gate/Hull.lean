module
public import OpenTuring.Theory.ZF.Independence.Gate.Derivation
public import OpenTuring.Theory.ZF.Independence.Interpretation.MarkedQuotient

@[expose] public section
/-! # Pointed hulls in models of the companion theory -/
namespace OpenTuring.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.Entailment
open OpenTuring.GateModel OpenTuring.Independence

instance eq_weaker_U : (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) ⪯ theoryU :=
  WeakerThan.ofAxm! fun {_} hσ => U_proves_eq hσ

/-- `U` proves the gate sentences. -/
theorem U_gate (k : ℕ) (φ : Semisentence ℒₛₑₜ (k + 2)) : theoryU ⊢ gateSent k φ :=
  U_of_cprov (gate_D (V := ℕ) k φ)

section Hull
variable {W : Type*} [SetStructure W]

private lemma witnessHull_of_gate {N : W → W → Prop} {source target : W}
    (h : semG N (hullGateGF () () ()) ![source, target]) :
    ∃ C, WitnessHull (fun u z => ¬ N z u) source C := by
  classical
  simp only [semG, hullGateGF, hullGateBodyGF, witnessesCoveredGF, hullClosedGF,
    Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  by_contra absent
  apply h
  intro C coverage closure
  exact absent ⟨C, (witnessCoverage (fun z => N z source) C).mp coverage,
    (matrixHullClosure N C).mp closure⟩

variable [Nonempty W] [W↓[ℒₛₑₜ] ⊧* theoryU]

/-- A definable negative matrix gives an unpointed hull in a model of U. -/
private lemma witnessHull_of_formula (k : ℕ) (φ : Semisentence ℒₛₑₜ (k + 2))
    (ps : Fin k → W) (u v : W) :
    ∃ C, WitnessHull (fun x y => ¬ φ.Eval (y :> x :> ps) Empty.elim) u C := by
  have h := models_of_provable (inferInstance : W↓[ℒₛₑₜ] ⊧* theoryU) (U_gate k φ)
  simp only [models_iff, gateSent, Semiformula.eval_allClosure] at h
  refine witnessHull_of_gate
    ((eval_toFound k φ ps (hullGateGF () () ()) (u :> v :> ps) ![u, v] ?_ ?_).mp (h _))
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rw [Subsingleton.elim i 0]; rfl
  · intro l
    rw [show (⟨2 + l, by omega⟩ : Fin (k + 2)) = (⟨l, l.2⟩ : Fin k).succ.succ from
      Fin.ext (by simp; omega)]
    simp

end Hull

/-! ## Closing the negative matrix -/

/-- Reverse the relation arguments and bind its parameters in one rewriting. -/
private def matrixParams {W : Type*} [DecidableEq W] (φ : Semiformula ℒₛₑₜ W 2) :
    Rew ℒₛₑₜ W 2 Empty (φ.fvarList.length + 2) :=
  Rew.bind (fun i => #⟨1 - i.val, by omega⟩) (fun x =>
    if hx : x ∈ φ.fvarList then
      #⟨φ.idxOfFVar x + 2, Nat.add_lt_add_right (List.idxOf_lt_length_iff.mpr hx) 2⟩
    else #0)

private lemma eval_matrixParams {W : Type*} [SetStructure W] [DecidableEq W] [Inhabited W]
    (φ : Semiformula ℒₛₑₜ W 2) (x y : W) :
    (matrixParams φ ▹ φ).Eval (y :> x :> fun i : Fin φ.fvarList.length => φ.enumerateFVar i)
      Empty.elim ↔ φ.Eval ![x, y] id := by
  rw [Semiformula.eval_rew]
  have args : (Semiterm.val (L := ℒₛₑₜ)
      (y :> x :> fun i : Fin φ.fvarList.length => φ.enumerateFVar i) Empty.elim ∘
      ⇑(matrixParams φ) ∘ Semiterm.bvar) = ![x, y] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rw [Subsingleton.elim i 0]; rfl
  rw [args]
  refine Semiformula.eval_iff_of_funEqOn φ fun z hz => ?_
  have occurs := Semiformula.mem_fvarList_iff_fvar?.mpr hz
  simp only [Function.comp_apply, matrixParams, Rew.bind_fvar, dite_eq_left occurs, Semiterm.val_bvar]
  let i : Fin φ.fvarList.length := ⟨φ.idxOfFVar z, List.idxOf_lt_length_iff.mpr occurs⟩
  change (y :> x :> fun i : Fin φ.fvarList.length => φ.enumerateFVar i) i.succ.succ = z
  simpa [i] using Semiformula.enumerateFVar_idxOfFVar occurs

/-! ## Hulls in the quotient -/

private theorem unpointedHulls_of_U {W : Type} [SetStructure W] [Nonempty W]
    [W↓[ℒₛₑₜ] ⊧* theoryU] (R : W → W → Prop) (hR : ℒₛₑₜ-relation R) (u : W) :
    ∃ C, WitnessHull R u C := by
  classical
  letI : Inhabited W := ⟨u⟩
  obtain ⟨φ, hφ⟩ := hR.definable
  let params : Fin φ.fvarList.length → W := fun i => φ.enumerateFVar i
  let matrix : Semisentence ℒₛₑₜ (φ.fvarList.length + 2) := ∼(matrixParams φ ▹ φ)
  have reads : (fun x y => ¬ matrix.Eval (y :> x :> params) Empty.elim) = R := by
    funext x y
    apply propext
    simp only [matrix, params, LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq,
      not_not, eval_matrixParams]
    simpa using hφ ![x, y]
  simpa only [reads] using witnessHull_of_formula φ.fvarList.length matrix params u u

/-- Models of `U` carry pointed hulls on their indiscernibility quotient. -/
theorem gateHull_of_U {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* theoryU] :
    GateHull (NQ (fun x y : W => x ∈ y)) :=
  gateHull_of_ambient (GateHull.ofWitnessHulls unpointedHulls_of_U)

/-- Models of `U` have an object with no members. -/
lemma empty_of_U {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* theoryU] :
    ∃ e : W, ∀ y, y ∉ e := by
  have := gateHull_of_U (W := W)
  obtain ⟨E, hE⟩ := exists_isEmpty (V := NQ (fun x y : W => x ∈ y))
  obtain ⟨e, rfl⟩ := cls_surj _ E
  exact ⟨e, fun y hy => hE (cls _ y) hy⟩

end OpenTuring.Halting
