module

public import NFCS149.ModelCalibration
public import NFCS149.ModelRowsSafety

/-! Internal soundness of every source command and refill.
The bottom marker is protected separately from the derivable stack entries.
The invariant applies to beta-coded iterations of nonstandard length.
-/

@[expose] public section
namespace NFCS149.ModelSource

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.Iteration OpenTuring.Arithmetic.Model.CantorStack
open NFCS149.ModelProofs

variable {A : Type} [L_arith.Structure A]

noncomputable def FieldsGood (phase top cache stack : A) : Prop :=
  ∃ bottom, leA A (ofNatA A 3) bottom ∧ Safe top ∧
    ((Safe cache ∧ Above Safe (pairC A bottom (zeroA A)) stack) ∨
      (phase = zeroA A ∧ cache = bottom ∧ stack = zeroA A))

noncomputable def Good (state : A) : Prop :=
  FieldsGood (phase state) (top state) (cache state) (stack state)

variable (hPA : A ⊨ PA)
include hPA

theorem fieldsGood_defined : FiniteDefinable L_arith A
    (fun xs : Fin 4 → A => FieldsGood (xs 0) (xs 1) (xs 2) (xs 3)) := by
  apply FiniteDefinable.ex
  exact (definable_le.app₂ (.const (ofNatA A 3)) (.proj 4)).and
    (((safe_defined hPA).reindex ![1]).and
      ((((safe_defined hPA).reindex ![2]).and
        (CantorStack.defined hPA (safe_defined hPA)
          ((pa_definableFun2_pairC hPA).app₂ (.proj 4) (.const (zeroA A))) (.proj 3))).or
        (((FiniteDefinableFunction.proj 0).eq (.const (zeroA A))).and
          (((FiniteDefinableFunction.proj 2).eq (.proj 4)).and
            ((FiniteDefinableFunction.proj 3).eq (.const (zeroA A)))))))

theorem good_defined : Definable1 A Good :=
  (fieldsGood_defined hPA).app
    (fs := ![fun xs => phase (xs 0), fun xs => top (xs 0),
      fun xs => cache (xs 0), fun xs => stack (xs 0)])
    (Fin.cases (phase_defined hPA) (Fin.cases (top_defined hPA)
      (Fin.cases (cache_defined hPA) (Fin.cases (stack_defined hPA) (fun i => i.elim0)))))

theorem good_code_iff (phase top parameter cache stack word : A) :
    Good (code phase top parameter cache stack word) ↔ FieldsGood phase top cache stack := by
  simp only [Good, ModelSource.phase, ModelSource.top, ModelSource.cache,
    ModelSource.stack, code, pa_fstC_pairC hPA, pa_sndC_pairC hPA]

private theorem bottom_nonzero {bottom : A} (bound : leA A (ofNatA A 3) bottom) :
    pairC A bottom (zeroA A) ≠ zeroA A := by
  intro equality
  have bottomZero := congrArg (fstC A) equality
  rw [pa_fstC_pairC hPA, pa_fstC_zero hPA] at bottomZero
  rw [bottomZero] at bound
  exact pa_not_lt_zero hPA (zeroA A)
    (pa_lt_of_lt_of_le hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 3)) bound)

private theorem fields_pop {bottom top stack : A}
    (bound : leA A (ofNatA A 3) bottom) (topSafe : Safe top)
    (stackSafe : Above Safe (pairC A bottom (zeroA A)) stack) :
    FieldsGood (zeroA A) top (fstC A stack) (sndC A stack) := by
  refine ⟨bottom, bound, topSafe, ?_⟩
  rcases CantorStack.pop hPA stackSafe with equality | ⟨safe, tail⟩
  · right
    simp only [equality, pa_fstC_pairC hPA, pa_sndC_pairC hPA, and_self]
  · exact Or.inl ⟨safe, tail⟩

theorem resume_good {phase top parameter cache stack word : A}
    (good : FieldsGood phase top cache stack) :
    Good (resume top parameter cache stack word) := by
  obtain ⟨bottom, bound, topSafe, current | ⟨_, cacheEq, stackEq⟩⟩ := good
  · have nonzero := CantorStack.nonzero hPA (bottom_nonzero hPA bound) current.2
    rw [resume, ite_eq_right nonzero, good_code_iff hPA]
    exact ⟨bottom, bound, topSafe, Or.inl current⟩
  · rw [resume, ite_eq_left stackEq, cacheEq, good_code_iff hPA]
    refine ⟨succA A bottom, ?_, safe_zero hPA,
      Or.inl ⟨safe_zero hPA, CantorStack.refl hPA Safe _⟩⟩
    exact pa_le_trans hPA bound ((pa_lt_iff_le_and_ne hPA).mp
      ((pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA bottom))).1

theorem command_good {phase top parameter cache stack word : A}
    (ready : phase ≠ zeroA A) (good : FieldsGood phase top cache stack) :
    Good (command hPA top parameter cache stack word) := by
  classical
  obtain ⟨bottom, bound, topSafe, ⟨cacheSafe, stackSafe⟩ | ⟨phaseZero, _⟩⟩ := good
  · by_cases pop : fstC A word = zeroA A
    · rw [command, ite_eq_left pop, good_code_iff hPA]
      exact fields_pop hPA bound topSafe stackSafe
    · by_cases compare : fstC A word = ofNatA A 1
      · rw [command, ite_eq_right pop, ite_eq_left compare, good_code_iff hPA]
        apply fields_pop hPA bound ?_ stackSafe
        split
        · rename_i equal
          have conditional := cacheSafe
          rw [equal] at conditional
          exact safe_mp hPA conditional topSafe
        · exact safe_zero hPA
      · rw [command, ite_eq_right pop, ite_eq_right compare, good_code_iff hPA]
        refine ⟨bottom, bound, safe_zero hPA, Or.inl ?_⟩
        exact ModelRows.output_safe hPA _ _ _ _ _ _
          ((pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA cache))
          (safe_header hPA cacheSafe) (CantorStack.push hPA topSafe stackSafe)
  · exact (ready phaseZero).elim

theorem next_good {state : A} (good : Good state) : Good (next hPA state) := by
  classical
  unfold next
  split
  · exact resume_good hPA good
  · rename_i ready
    exact command_good hPA ready good

theorem initial_good : Good (initialSource (A := A)) := by
  rw [initialSource, good_code_iff hPA]
  refine ⟨ofNatA A 3, pa_le_refl hPA _, safe_zero hPA, Or.inl ⟨safe_zero hPA, ?_⟩⟩
  have sentinel : pairC A (ofNatA A 3) (zeroA A) = ofNatA A 6 := by
    change cPairA A (zeroA A) (ofNatA A 3) = ofNatA A 6
    have numerical : cPairA Nat 0 3 = 6 := by
      simp [cPairA, triA, divA_nat]
    simpa only [pa_ofNat_zero, numerical] using
      OpenTuring.Arithmetic.Model.BinaryHistory.pa_ofNat_cPair hPA 0 3
  rw [← sentinel]
  exact CantorStack.refl hPA Safe _

/-- No protected bottom marker can be read as a proof at command entry. -/
theorem alarm_sound {state : A} (good : Good state) (stopped : alarm state) :
    Generated (ofNatA A 2) := by
  obtain ⟨_, _, _, current | ⟨phaseZero, _⟩⟩ := good
  · exact (safe_two_iff hPA).mp (stopped.2.2 ▸ current.1)
  · exact (stopped.1 phaseZero).elim

theorem iteration_sound {length final : A}
    (ran : Iterates (next hPA) length (initialSource (A := A)) final)
    (stopped : alarm final) : Generated (ofNatA A 2) := by
  obtain ⟨a, b, trace⟩ := ran
  apply alarm_sound hPA ?_ stopped
  exact OpenTuring.Arithmetic.BetaTraces.invariant hPA
    (R := fun x y => y = next hPA x) (P := Good) (good_defined hPA)
    (fun good edge => edge ▸ next_good hPA good) (initial_good hPA) trace

end NFCS149.ModelSource

namespace NFCS149
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory

/-- Every internal halting history of the literal machine yields an internal
detachment proof of the alarm in its actual seven-row numerical calculus. -/
theorem internal_generated_two_of_halting {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
    (halting : A ⊨ sigma1Halts machine) : ModelProofs.Generated (ofNatA A 2) := by
  obtain ⟨length, final, ran, stopped⟩ := (internal_halts_iff_source hPA).mp halting
  exact ModelSource.iteration_sound hPA ran stopped

end NFCS149
