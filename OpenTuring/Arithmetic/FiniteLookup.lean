module
public import OpenTuring.Arithmetic.Numerals
@[expose] public section

namespace OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A finite numeral table with an explicit default, interpreted internally. -/
noncomputable def finiteLookup (fallback : Nat) : List Nat → M → M
  | [], _ => fallback
  | a :: rest, q => if q = 0 then (a : M) else finiteLookup fallback rest (q-1)

theorem finiteLookup_cast (fallback : Nat) (table : List Nat) (q : Nat) :
    finiteLookup (M := M) fallback table (q : M) = (table[q]?.getD fallback : M) := by
  induction table generalizing q with
  | nil => simp [finiteLookup]
  | cons a rest ih =>
    cases q with
    | zero => simp [finiteLookup]
    | succ q => simp [finiteLookup,ih]

theorem finiteLookup_terminal (fallback : Nat) (table : List Nat) {q : M}
    (terminal : (table.length : M) ≤ q) : finiteLookup fallback table q = (fallback : M) := by
  induction table generalizing q with
  | nil => rfl
  | cons a rest ih =>
    have lower : (rest.length : M)+1 ≤ q := by simpa using terminal
    have positive : 0 < q := lt_of_lt_of_le (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)) lower
    simp only [finiteLookup,positive.ne',↓reduceIte]
    apply ih
    exact (le_tsub_iff_right (pos_iff_one_le.mp positive)).mpr lower

@[definability] theorem finiteLookup_definable (fallback : Nat) (table : List Nat) :
    𝚺ᴬ₁-Function₁ (finiteLookup (M := M) fallback table) := by
  induction table with
  | nil => simp only [finiteLookup]; definability
  | cons a rest ih =>
    have graph : 𝚺ᴬ₁.Definable (fun v : Fin 2 → M =>
        (v 1 = 0 ∧ v 0 = (a : M)) ∨
        (v 1 ≠ 0 ∧ v 0 = finiteLookup fallback rest (v 1-1))) := by definability
    exact graph.of_iff (fun v => by
      by_cases zero : v 1 = 0 <;> simp [finiteLookup,zero])

end OpenTuring.Arithmetic.Machine
