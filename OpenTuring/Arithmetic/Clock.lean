module
public import OpenTuring.Machine.Packed
public import OpenTuring.Arithmetic.CodedTransition
public import Foundation.FirstOrder.Arithmetic.Exponential.Exp

/-! The arithmetic clock for fixed-width packed tables. -/

@[expose] public section

namespace OpenTuring.Arithmetic.Machine

open OpenTuring.Machine.Packed

variable {format : OpenTuring.Machine.Packed.RowFormat}

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Packed row lookup uses the same bit order and stride as the literal
table. The arithmetic uses division by a power of two for the shift. -/
def rowDef (table : Table format) : 𝚺ᴬ₁.Semisentence 3 :=
  let bits := table.bits
  let width := format.width
  let radix := format.radix
  .mkSigma “d q r. ∃ bit, !remDef bit r 2 ∧ ∃ p,
    !expDef p (↑width * (2 * q + bit)) ∧ ∃ a, !divDef a ↑bits p ∧ !remDef d a ↑radix”

/-- Freeze a configuration once its state is outside the working states,
so arithmetic iteration is total. -/
def tickDef (machine : Machine format) : 𝚺ᴬ₁.Semisentence 2 :=
  let limit := machine.workingStates
  .mkSigma “after before. ∃ q l r, !pair₃Def before q l r ∧
    ((¬q < ↑limit ∧ after = before) ∨
      (q < ↑limit ∧ ∃ d, !(rowDef machine.table) d q r ∧
        ∃ n w, !divDef n d 4 ∧ ∃ half, !divDef half d 2 ∧ !remDef w half 2 ∧
        ∃ dir rt, !remDef dir d 2 ∧ !divDef rt r 2 ∧
          ((dir = 1 ∧ !pair₃Def after n (2 * l + w) rt) ∨
           (dir = 0 ∧ ∃ lt v, !divDef lt l 2 ∧ !remDef v l 2 ∧
             !pair₃Def after n lt (4 * rt + 2 * w + v)))))”

def clockBlueprint (machine : Machine format) : PR.Blueprint 1 :=
  iterationBlueprint (tickDef machine)

def haltingSystem (machine : Machine format) (start : Nat) : OpenTuring.Arithmetic.CodedTransition where
  step := tickDef machine
  initial := .mkSigma “code. code = ↑start”
  observe := .mkSigma “out. ∃ q l r, !pair₃Def out q l r ∧ ¬q < ↑(machine.workingStates)”

def haltsFromDef (machine : Machine format) (start : Nat) : 𝚺ᴬ₁.Semisentence 0 :=
  (haltingSystem machine start).reaches

def haltsDef (machine : Machine format) := haltsFromDef machine 0

section Semantics

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def encode (state left right : M) : M := ⟪state,left,right⟫

theorem encode_projections (code : M) : encode (π₁ code) (π₁ (π₂ code)) (π₂ (π₂ code)) = code := by
  simp [encode]

noncomputable def divIn (a b : M) : M := a / b
noncomputable def remIn (a b : M) : M := a % b

noncomputable def digit (table : Table format) (state right : M) : M :=
  remIn (divIn (table.bits : M) (Exp.exp ((format.width : M) * (2 * state + remIn right 2))))
    (format.radix : M)

theorem rowDef_eval (table : Table format) (d q r : M) :
    (rowDef table).val.Evalb ![d,q,r] ↔ d = digit table q r := by
  simp [rowDef,digit,divIn,remIn,rem_defined.iff,exp_defined_deltaZero.iff,div_defined.iff,numeral_eq_natCast]

noncomputable def tick (machine : Machine format) (code : M) : M := by
  classical
  let q := π₁ code
  let l := π₁ (π₂ code)
  let r := π₂ (π₂ code)
  let d := digit machine.table q r
  let n := divIn d 4
  let w := remIn (divIn d 2) 2
  let rt := divIn r 2
  exact if q < (machine.workingStates : M) then
    if remIn d 2 = 1 then encode n (2*l+w) rt
    else encode n (divIn l 2) (4*rt+2*w+remIn l 2)
  else code

theorem tickDef_eval (machine : Machine format) (after before : M) :
    (tickDef machine).val.Evalb ![after,before] ↔ after = tick machine before := by
  classical
  have unpacked : (tickDef machine).val.Evalb ![after,before] ↔
      ∃ q l r, before = encode q l r ∧
        ((¬q < (machine.workingStates : M) ∧ after = before) ∨
        (q < (machine.workingStates : M) ∧
          let d := digit machine.table q r
          (d % 2 = 1 ∧ after = encode (d/4) (2*l+d/2%2) (r/2)) ∨
          (d % 2 = 0 ∧ after = encode (d/4) (l/2) (4*(r/2)+2*(d/2%2)+l%2)))) := by
    simp [tickDef,encode,rowDef_eval,pair₃_defined.iff,div_defined.iff,rem_defined.iff,numeral_eq_natCast,add_assoc]
  rw [unpacked]
  constructor
  · rintro ⟨q,l,r,rfl,closed | ⟨working,move⟩⟩
    · exact closed.2.trans (by simp [tick,encode,closed.1])
    · rcases move with ⟨direction,eq⟩ | ⟨direction,eq⟩
      · simpa [tick,divIn,remIn,encode,working,direction] using eq
      · simpa [tick,divIn,remIn,encode,working,direction] using eq
  · rintro rfl
    let q := π₁ before
    let l := π₁ (π₂ before)
    let r := π₂ (π₂ before)
    refine ⟨q,l,r,(encode_projections before).symm,?_⟩
    by_cases working : q < (machine.workingStates : M)
    · refine Or.inr ⟨working,?_⟩
      rcases mod_two (digit machine.table q r) with low | high
      · exact Or.inr ⟨low,by simp [tick,divIn,remIn,q,l,r,working,low]⟩
      · exact Or.inl ⟨high,by simp [tick,divIn,remIn,q,l,r,working,high]⟩
    · exact Or.inl ⟨working,by simp [tick,q,working]⟩

noncomputable def clockConstruction (machine : Machine format) :
    PR.Construction M (clockBlueprint machine) :=
  iterationConstruction (tickDef machine) (tick machine) (tickDef_eval machine)

noncomputable def clock (machine : Machine format) (n start : M) : M :=
  (clockConstruction machine).result ![start] n

theorem clock_eval (machine : Machine format) (out time start : M) :
    (clockBlueprint machine).resultDef.val.Evalb ![out,time,start] ↔
      out = clock machine time start := by
  simp only [(clockConstruction machine).result_defined_iff,Matrix.cons_val_zero,
    Matrix.cons_val_succ,clock]
  rfl

theorem clock_eval_vector (machine : Machine format) (args : Fin 3 → M) :
    (clockBlueprint machine).resultDef.val.Evalb args ↔
      args 0 = clock machine (args 1) (args 2) := by
  simpa only [← Matrix.fun_eq_vec_three args] using
    clock_eval machine (args 0) (args 1) (args 2)

@[simp] theorem clock_zero (machine : Machine format) (start : M) : clock machine 0 start = start := by
  unfold clock
  rw [PR.Construction.result_zero]
  rfl

@[simp] theorem clock_succ (machine : Machine format) (n start : M) :
    clock machine (n+1) start = tick machine (clock machine n start) := by
  unfold clock
  rw [PR.Construction.result_succ]
  rfl

theorem clock_one (machine : Machine format) (start : M) :
    clock machine 1 start = tick machine start := by
  simpa only [zero_add,clock_zero] using clock_succ machine (0 : M) start

@[definability] instance clock_definable (machine : Machine format) : 𝚺ᴬ₁-Function₂ (clock (M := M) machine) := by
  have defined : 𝚺ᴬ₁-Function₂ (clock (M := M) machine) via (clockBlueprint machine).resultDef := by
    refine .mk fun v => ?_
    rw [Matrix.fun_eq_vec_three v]
    exact clock_eval machine _ _ _
  exact defined.to_definable

theorem clock_add (machine : Machine format) (m n start : M) :
    clock machine (m+n) start = clock machine n (clock machine m start) := by
  induction n using ISigma1.sigma1_succ_induction with
  | zero => simp
  | succ n ih => rw [← add_assoc,clock_succ,clock_succ,ih]
  | hP => definability

noncomputable def haltingReading (machine : Machine format) (start : Nat) :
    (haltingSystem machine start).Reading M where
  tick := tick machine
  starts := fun c => c = (start : M)
  observed := fun out => ¬π₁ out < (machine.workingStates : M)
  step_iff := tickDef_eval machine
  initial_iff _ := by simp [haltingSystem, numeral_eq_natCast]
  observe_iff out := by
    have decode : (∃ q l r : M, out = encode q l r ∧ ¬q < (machine.workingStates : M)) ↔
        ¬π₁ out < (machine.workingStates : M) :=
      ⟨fun ⟨_, _, _, eq, h⟩ => by simpa [eq, encode] using h,
        fun h => ⟨_, _, _, (encode_projections _).symm, h⟩⟩
    simpa [haltingSystem, encode, pair₃_defined.iff, numeral_eq_natCast, -not_lt] using decode

theorem haltsFromDef_eval (machine : Machine format) (start : Nat) :
    (haltsFromDef machine start).val.Evalb (![] : Fin 0 → M) ↔
      ∃ time : M, ¬π₁ (clock machine time (start : M)) < (machine.workingStates : M) := by
  rw [haltsFromDef, OpenTuring.Arithmetic.CodedTransition.reaches_iff (haltingReading machine start)]
  change (∃ c t : M, c = (start : M) ∧ ¬π₁ (clock machine t c) < _) ↔ _
  simp

theorem haltsDef_eval (machine : Machine format) :
    (haltsDef machine).val.Evalb (![] : Fin 0 → M) ↔
      ∃ time : M, ¬π₁ (clock machine time 0) < (machine.workingStates : M) := by
  simpa [haltsDef] using haltsFromDef_eval (M := M) machine 0

end Semantics
end OpenTuring.Arithmetic.Machine
