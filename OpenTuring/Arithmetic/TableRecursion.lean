module
public import Foundation.FirstOrder.Arithmetic.HFS.Vec
@[expose] public section

namespace OpenTuring.ArithmeticModel.TableRecursion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- A recursion step sees the internally finite table of all earlier
values. This supports structural recoding without an external induction
on possibly nonstandard syntax. -/
def blueprint (graph : 𝚺ᴬ₁.Semisentence 3) : PR.Blueprint 0 where
  zero := .mkSigma “out. out = 0”
  succ := .mkSigma “out past index. ∃ value, !graph value index past ∧ !concatDef out past value”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {step : V → V → V} {graph : 𝚺ᴬ₁.Semisentence 3}

noncomputable def construction (defined : 𝚺ᴬ₁-Function₂ step via graph) :
    PR.Construction V (blueprint graph) where
  zero _ := 0
  succ _ index past := concat past (step index past)
  zero_defined := .mk fun v => by simp [blueprint]
  succ_defined := .mk fun v => by simp [blueprint,defined.iff]

noncomputable def table (defined : 𝚺ᴬ₁-Function₂ step via graph) (n : V) : V :=
  (construction defined).result ![] n

variable (defined : 𝚺ᴬ₁-Function₂ step via graph)

@[simp] theorem table_zero : table defined 0 = 0 := by simp [table,construction]

@[simp] theorem table_succ (n : V) :
    table defined (n + 1) = concat (table defined n) (step n (table defined n)) := by
  simp [table,construction]

@[definability] instance table_definable : 𝚺ᴬ₁-Function₁ (table defined) :=
  ((construction defined).result_defined).to_definable

@[simp] theorem table_length (n : V) : len (table defined n) = n := by
  induction n using ISigma1.sigma1_succ_induction with
  | zero => simp
  | succ n ih => simp [ih]
  | hP => definability

/-- Lookup of an already computed value is independent of later steps. -/
theorem table_stable {i n : V} (earlier : i < n) :
    (table defined n).[i] = (table defined (i + 1)).[i] := by
  induction n using ISigma1.sigma1_succ_induction with
  | zero => simp at earlier
  | succ n ih =>
    rcases lt_or_eq_of_le (le_iff_lt_succ.mpr earlier) with before | rfl
    · rw [table_succ,concat_nth_lt _ _ (by simpa using before)]
      exact ih before
    · rfl
  | hP => definability

noncomputable def result (n : V) : V := (table defined (n + 1)).[n]

def resultGraph (graph : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “value index. ∃ past, !(blueprint graph).resultDef past (index + 1) ∧ !nthDef value past index”

theorem result_defined : 𝚺ᴬ₁-Function₁ (result defined) via resultGraph graph :=
  .mk fun v => by
    simp [resultGraph,(construction defined).result_defined_iff,result,table,Matrix.empty_eq]

@[definability] instance result_definable : 𝚺ᴬ₁-Function₁ (result defined) := by
  exact (result_defined defined).to_definable

theorem result_eq (n : V) : result defined n = step n (table defined n) := by
  simp only [result,table_succ]
  exact concat_nth_len' _ _ (table_length defined n)

theorem table_lookup {i n : V} (earlier : i < n) :
    (table defined n).[i] = result defined i := table_stable defined earlier

end OpenTuring.ArithmeticModel.TableRecursion
