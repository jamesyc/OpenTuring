module
public import Foundation.FirstOrder.Arithmetic.HFS.PRF
public import Foundation.FirstOrder.Arithmetic.Exponential.Exp
public import OpenTuring.Arithmetic.Clock
public import OpenTuring.Machine.Offset

@[expose] public section
namespace OpenTuring.Arithmetic.Machine.Offset

variable {format : OpenTuring.Machine.Packed.RowFormat}

open OpenTuring.Machine.Offset

section Syntax

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def rowDef (table : Table format) : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “d q r. ∃ b, !remDef b r 2 ∧ ∃ p,
    !expDef p (↑(format.width) * (2 * q + b)) ∧ ∃ a,
      !divDef a ↑(table.bits) p ∧ !remDef d a ↑(format.radix)”

def tickDef (table : Table format) : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “after before.
    ∃ q, ∃ l, ∃ r, !pair₃Def before q l r ∧ ∃ d, !(rowDef table) d q r ∧
    ((d = 0 ∧ after = before) ∨
    ∃ c, d = c + 1 ∧ ∃ k, !divDef k c 4 ∧ ∃ w, !remDef w c 2 ∧
    ∃ h, !divDef h c 2 ∧ ∃ dr, !remDef dr h 2 ∧
    ∃ rt, !divDef rt r 2 ∧
    ((dr = 1 ∧ !pair₃Def after k (2 * l + w) rt) ∨
      (dr = 0 ∧ ∃ lt, !divDef lt l 2 ∧ ∃ v, !remDef v l 2 ∧
        !pair₃Def after k lt (4 * rt + 2 * w + v))))”

def machineBlueprint (table : Table format) : PR.Blueprint 0 where
  zero := .mkSigma “x. x = 0”
  succ := .mkSigma “y x t. !(tickDef table) y x”

def haltsDef (table : Table format) : 𝚺ᴬ₁.Semisentence 0 :=
  .mkSigma “∃ t, ∃ x, !((machineBlueprint table).resultDef) x t ∧
    ∃ q, ∃ l, ∃ r, !pair₃Def x q l r ∧ !(rowDef table) 0 q r”

section Models

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelDiv (a b : V) : V := a / b
noncomputable def modelSub (a b : V) : V := a - b
noncomputable def modelRem (a b : V) : V := a % b

noncomputable def modelDigit (table : Table format) (q r : V) : V :=
  modelRem (modelDiv (ORingStructure.numeral table.bits : V) (Exp.exp ((format.width : V) * (2 * q + modelRem r 2)))) (format.radix : V)

theorem rowDef_eval (table : Table format) (d q r : V) :
    (rowDef table).val.Evalb ![d, q, r] ↔ d = modelDigit table q r := by
  simp [rowDef, modelDigit, modelDiv, modelRem, rem_defined.iff, exp_defined_deltaZero.iff, div_defined.iff, numeral_eq_natCast]

noncomputable def modelTick (table : Table format) (state : V) : V := by
  classical
  exact
    let q := π₁ state
    let l := π₁ (π₂ state)
    let r := π₂ (π₂ state)
    let d := modelDigit table q r
    if d = 0 then state
    else
      let c := modelSub d 1
      let next := modelDiv c 4
      let w := modelRem c 2
      if modelRem (modelDiv c 2) 2 = 1 then ⟪next, 2*l+w, modelDiv r 2⟫
      else ⟪next, modelDiv l 2, 4*modelDiv r 2+2*w+modelRem l 2⟫

theorem tickDef_unpack (table : Table format) (after before : V) :
    (tickDef table).val.Evalb ![after, before] ↔
      ∃ q l r, before = ⟪q, l, r⟫ ∧
        ((modelDigit table q r = 0 ∧ after = before) ∨
        ∃ c, modelDigit table q r = c + 1 ∧
          (((c / 2) % 2 = 1 ∧ after = ⟪c / 4, 2*l+c%2, r/2⟫) ∨
          ((c / 2) % 2 = 0 ∧ after = ⟪c / 4, l/2, 4*(r/2)+2*(c%2)+l%2⟫))) := by
  simp [tickDef, rowDef_eval, pair₃_defined.iff, div_defined.iff, rem_defined.iff, add_assoc]

private theorem triple_eta (x : V) : x = ⟪π₁ x, π₁ (π₂ x), π₂ (π₂ x)⟫ := by
  simp

theorem tickDef_eval (table : Table format) (after before : V) :
    (tickDef table).val.Evalb ![after, before] ↔ after = modelTick table before := by
  classical
  rw [tickDef_unpack]
  constructor
  · rintro ⟨q, l, r, rfl, ⟨zero, eq⟩ | ⟨code, digit, high | low⟩⟩
    · simpa [modelTick, zero] using eq
    · obtain ⟨direction, eq⟩ := high
      simpa [modelTick, modelDiv, modelRem, modelSub, digit, direction] using eq
    · obtain ⟨direction, eq⟩ := low
      simpa [modelTick, modelDiv, modelRem, modelSub, digit, direction] using eq
  · rintro rfl
    let q := π₁ before
    let l := π₁ (π₂ before)
    let r := π₂ (π₂ before)
    refine ⟨q, l, r, triple_eta before, ?_⟩
    let digit := modelDigit table q r
    by_cases zero : digit = 0
    · exact Or.inl ⟨zero, by
        dsimp [digit, q, r] at zero
        simp [modelTick, zero]⟩
    · let c := digit - 1
      have le : (1 : V) ≤ digit := by
        exact le_of_not_gt (fun h => zero (lt_one_iff_eq_zero.mp h))
      have code : digit = c + 1 := (tsub_add_cancel_of_le le).symm
      refine Or.inr ⟨c, code, ?_⟩
      rcases mod_two (c / 2) with dir | dir
      · refine Or.inr ⟨dir, ?_⟩
        dsimp [digit, q, r] at zero
        dsimp [c, digit, q, r] at dir
        simp [modelTick, modelDiv, modelRem, modelSub, q, l, r, c, digit, zero, dir]
      · refine Or.inl ⟨dir, ?_⟩
        dsimp [digit, q, r] at zero
        dsimp [c, digit, q, r] at dir
        simp [modelTick, modelDiv, modelRem, modelSub, q, l, r, c, digit, zero, dir]

noncomputable def machineConstruction (table : Table format) :
    PR.Construction V (machineBlueprint table) where
  zero := fun _ => 0
  succ := fun _ _ x => modelTick table x
  zero_defined := .mk fun v => by simp [machineBlueprint]
  succ_defined := .mk fun v => by
    simpa [machineBlueprint] using tickDef_eval table (v 0) (v 1)

noncomputable def atTime (table : Table format) (t : V) : V :=
  (machineConstruction table).result ![] t

@[simp] theorem atTime_zero (table : Table format) : atTime table (0 : V) = 0 := by
  simp [atTime, machineConstruction]

@[simp] theorem atTime_succ (table : Table format) (t : V) :
    atTime table (t + 1) = modelTick table (atTime table t) := by
  simp [atTime, machineConstruction]

theorem haltsDef_eval (table : Table format) :
    (haltsDef table).val.Evalb (![] : Fin 0 → V) ↔
      ∃ t : V, modelDigit table (π₁ (atTime table t)) (π₂ (π₂ (atTime table t))) = 0 := by
  simp [haltsDef, rowDef_eval, pair₃_defined.iff, (machineConstruction (V := V) table).result_defined_iff]
  constructor
  · rintro ⟨t, q, l, r, packed, stop⟩
    have params : (fun _ : Fin 0 => t) = (![] : Fin 0 → V) := by
      funext i
      exact i.elim0
    rw [params] at packed
    refine ⟨t, ?_⟩
    unfold atTime
    rw [packed]
    simpa using stop.symm
  · rintro ⟨t, stop⟩
    have params : (fun _ : Fin 0 => t) = (![] : Fin 0 → V) := by
      funext i
      exact i.elim0
    have unpacked : (machineConstruction table).result (fun _ : Fin 0 => t) t =
        ⟪π₁ (atTime table t), π₁ (π₂ (atTime table t)), π₂ (π₂ (atTime table t))⟫ := by
      rw [params]
      exact triple_eta _
    exact ⟨t, _, _, _, unpacked, stop.symm⟩

end Models

end Syntax

end OpenTuring.Arithmetic.Machine.Offset
