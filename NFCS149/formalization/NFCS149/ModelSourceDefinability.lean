module

public import NFCS149.ModelSource

/-! Uniform arithmetic graphs for the complete source command iteration. -/

@[expose] public section
namespace NFCS149.ModelSource

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.ModelMacros
open OpenTuring.Calculus.BinaryImplication.Model
open NFCS149.RegisterProgram NFCS149.ModelRegisterMacros
open NFCS149.RegisterMacros (label)

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA
local notation "𝟘" => zeroA A
local notation "𝟙" => ofNatA A 1

theorem code_defined {n : Nat} {p t b c s w : (Fin n → A) → A}
    (dp : FiniteDefinableFunction L_arith A p)
    (dt : FiniteDefinableFunction L_arith A t)
    (db : FiniteDefinableFunction L_arith A b)
    (dc : FiniteDefinableFunction L_arith A c)
    (ds : FiniteDefinableFunction L_arith A s)
    (dw : FiniteDefinableFunction L_arith A w) :
    FiniteDefinableFunction L_arith A (fun xs => code (p xs) (t xs) (b xs) (c xs) (s xs) (w xs)) :=
  (pa_definableFun2_pairC hPA).app₂ dp ((pa_definableFun2_pairC hPA).app₂ dt
    ((pa_definableFun2_pairC hPA).app₂ db ((pa_definableFun2_pairC hPA).app₂ dc
      ((pa_definableFun2_pairC hPA).app₂ ds dw))))

theorem phase_defined : DefinableFun1 A phase := pa_definableFun1_fstC hPA
theorem top_defined : DefinableFun1 A top :=
  DefinableFun1.comp (f := fstC A) (pa_definableFun1_fstC hPA) (pa_definableFun1_sndC hPA)
theorem parameter_defined : DefinableFun1 A parameter :=
  DefinableFun1.comp (f := top) (top_defined hPA) (pa_definableFun1_sndC hPA)
theorem cache_defined : DefinableFun1 A cache :=
  DefinableFun1.comp (f := parameter) (parameter_defined hPA) (pa_definableFun1_sndC hPA)
theorem stack_defined : DefinableFun1 A stack :=
  DefinableFun1.comp (f := cache) (cache_defined hPA) (pa_definableFun1_sndC hPA)
theorem word_defined : DefinableFun1 A word :=
  DefinableFun1.comp (f := sndC A) (pa_definableFun1_sndC hPA)
    (DefinableFun1.comp (f := sndC A) (pa_definableFun1_sndC hPA)
      (DefinableFun1.comp (f := sndC A) (pa_definableFun1_sndC hPA)
        (DefinableFun1.comp (f := sndC A) (pa_definableFun1_sndC hPA) (pa_definableFun1_sndC hPA))))

theorem resume_defined : FiniteDefinableFunction L_arith A
    (fun xs : Fin 5 → A => resume (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)) := by
  classical
  exact FiniteDefinableFunction.conditional ((FiniteDefinableFunction.proj 3).eq (.const 𝟘))
    (code_defined hPA (.const 𝟙) (.const 𝟘) (.proj 1) (.const 𝟘)
      ((pa_definableFun2_pairC hPA).app₂ (definable_succ.comp (.proj 2)) (.const 𝟘))
      (definable_add.app₂ (.proj 4) (.proj 2)))
    (code_defined hPA (.const 𝟙) (.proj 0) (.proj 1) (.proj 2) (.proj 3) (.proj 4))

theorem command_defined : FiniteDefinableFunction L_arith A
    (fun xs : Fin 5 → A => command hPA (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)) := by
  classical
  have tag := FiniteDefinableFunction.comp (pa_definableFun1_fstC hPA) (.proj (4 : Fin 5))
  have unread := FiniteDefinableFunction.comp (pa_definableFun1_sndC hPA) (.proj (4 : Fin 5))
  have immediate := FiniteDefinableFunction.comp (pa_definableFun1_fstC hPA) unread
  have rest := FiniteDefinableFunction.comp (pa_definableFun1_sndC hPA) unread
  have incremented := definable_add.app₂ (.proj 1) immediate
  have first := FiniteDefinableFunction.comp (pa_definableFun1_fstC hPA) (.proj (3 : Fin 5))
  have remaining := FiniteDefinableFunction.comp (pa_definableFun1_sndC hPA) (.proj (3 : Fin 5))
  have compared := FiniteDefinableFunction.conditional
    ((FiniteDefinableFunction.proj 2).eq (imp_defined hPA (.proj 0) incremented))
    incremented (.const 𝟘)
  have rank := (pa_definableFun2_sub hPA).app₂
    ((pa_definableFun2_sub hPA).app₂ tag (.const 𝟙)) (.const 𝟙)
  have generated := (ModelRows.output_defined hPA).app
    (gs := ![fun xs => addA A (xs 1) (fstC A (sndC A (xs 4))),
      fun xs => subA A (subA A (fstC A (xs 4)) 𝟙) 𝟙,
      fun xs => succA A (xs 2), fun xs => ModelCalculus.header (xs 2),
      fun xs => pairC A (xs 0) (xs 3)])
    (Fin.cases incremented (Fin.cases rank (Fin.cases (definable_succ.comp (.proj 2))
      (Fin.cases (imp_defined hPA (.const 𝟘) (.proj 2))
        (Fin.cases ((pa_definableFun2_pairC hPA).app₂ (.proj 0) (.proj 3)) (fun i => i.elim0))))))
  exact FiniteDefinableFunction.conditional (tag.eq (.const 𝟘))
    (code_defined hPA (.const 𝟘) (.proj 0) incremented first remaining rest)
    (FiniteDefinableFunction.conditional (tag.eq (.const 𝟙))
      (code_defined hPA (.const 𝟘) compared (.const 𝟘) first remaining rest)
      (code_defined hPA (.const 𝟘) (.const 𝟘) (.const 𝟘)
        (FiniteDefinableFunction.comp (pa_definableFun1_fstC hPA) generated)
        (FiniteDefinableFunction.comp (pa_definableFun1_sndC hPA) generated) rest))

theorem next_defined : DefinableFun1 A (next hPA) := by
  classical
  have fields : ∀ i : Fin 5, FiniteDefinableFunction L_arith A
      (![fun xs : Fin 1 → A => top (xs 0), fun xs => parameter (xs 0),
        fun xs => cache (xs 0), fun xs => stack (xs 0), fun xs => word (xs 0)] i) :=
    Fin.cases (top_defined hPA) (Fin.cases (parameter_defined hPA)
    (Fin.cases (cache_defined hPA) (Fin.cases (stack_defined hPA)
      (Fin.cases (word_defined hPA) (fun i => i.elim0)))))
  exact FiniteDefinableFunction.conditional ((phase_defined hPA).eq (.const 𝟘))
    ((resume_defined hPA).app (gs := ![fun xs => top (xs 0), fun xs => parameter (xs 0),
      fun xs => cache (xs 0), fun xs => stack (xs 0), fun xs => word (xs 0)]) fields)
    ((command_defined hPA).app (gs := ![fun xs => top (xs 0), fun xs => parameter (xs 0),
      fun xs => cache (xs 0), fun xs => stack (xs 0), fun xs => word (xs 0)]) fields)

theorem alarm_defined : Definable1 A alarm :=
  ((phase_defined hPA).eq (.const 𝟘)).not.and
    (((FiniteDefinableFunction.comp (pa_definableFun1_fstC hPA) (word_defined hPA)).eq (.const 𝟘)).and
      ((cache_defined hPA).eq (.const (ofNatA A 2))))

theorem native_defined : DefinableFun1 A (fun state => encodeRMStateA A (native state)) := by
  classical
  have registers := bank_defined (.const 𝟘) (top_defined hPA) (.const 𝟘)
    (parameter_defined hPA) (cache_defined hPA) (.const 𝟘) (stack_defined hPA) (word_defined hPA)
  have packed := OpenTuring.Arithmetic.RegisterDefinability.pack hPA registers
  have counter := FiniteDefinableFunction.conditional ((phase_defined hPA).eq (.const 𝟘))
    (.const (ofNatA A (label 0).val)) (.const (ofNatA A (label 8).val))
  have result := (pa_definableFun2_cPair hPA).app₂ counter packed
  have same : (fun xs : Fin 1 → A => encodeRMStateA A (native (xs 0))) =
      fun xs => cPairA A
        (if phase (xs 0) = 𝟘 then ofNatA A (label 0).val else ofNatA A (label 8).val)
        (packFinA A (bank 𝟘 (top (xs 0)) 𝟘 (parameter (xs 0)) (cache (xs 0))
          𝟘 (stack (xs 0)) (word (xs 0)))) := by
    funext xs
    by_cases waiting : phase (xs 0) = 𝟘 <;>
      simp only [native, encodeRMStateA, waiting, ite_true, ite_false]
  rw [show DefinableFun1 A (fun state => encodeRMStateA A (native state)) =
      FiniteDefinableFunction L_arith A (fun xs : Fin 1 → A => encodeRMStateA A (native (xs 0))) from rfl,
    same]
  exact result

/-- The two-phase source loop and the actual register program have exactly
the same internal halting histories. -/
theorem simulation : IterationSimulation program (next hPA) alarm native where
  next_defined := next_defined hPA
  terminal_defined := alarm_defined hPA
  native_defined := native_defined hPA
  advance := advance hPA
  progress := fun state _ => progress hPA state
  live := live
  halt := alarm_halts hPA

theorem halts_iff (state : A) :
    ArithRMHalts A program (native state) ↔ IterationHalts (next hPA) alarm state :=
  (simulation hPA).halts_iff hPA state

end NFCS149.ModelSource
