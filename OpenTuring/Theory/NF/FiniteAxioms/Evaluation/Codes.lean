module
public import OpenTuring.Encoding.Pairing.Square.Decoder
public import OpenTuring.Theory.NF.FiniteAxioms.NumericalSyntax

/-! Actual numerical decoding for the finite NF evaluation language. The
thirty-two tags are the existing language symbols. Every other number is a
null code; the zero returned by a decoder coordinate is not its semantic value
in a typed tower. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.Codes
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Encoding.Pairing
variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem pairValue_eq (left right : V) : Numerical.pairValue left right = Square.pair left right := rfl

theorem binaryValue_eq (tag : Fin 32) (left right : V) :
    Numerical.binaryValue tag left right = Square.binary (tag.val : V) left right := by
  simp only [Numerical.binaryValue,numeral_eq_natCast]
  rfl

def recognized (code : V) : Prop := Square.Decoder.recognized 32 code
noncomputable def symbol (code : V) : V := Square.Decoder.symbol 32 code
noncomputable def first (code : V) : V := Square.Decoder.first 32 code
noncomputable def second (code : V) : V := Square.Decoder.second 32 code

theorem symbol_lt {code : V} (yes : recognized code) : symbol code < 32 := Square.Decoder.symbol_lt yes
theorem first_lt {code : V} (yes : recognized code) : first code < code := Square.Decoder.first_lt yes
theorem second_lt {code : V} (yes : recognized code) : second code < code := Square.Decoder.second_lt yes

theorem decompose {code : V} (yes : recognized code) :
    ∃ tag : Fin 32, symbol code = (tag.val : V) ∧
      code = Numerical.binaryValue tag (first code) (second code) := by
  have bound : symbol code < ((32 : Nat) : V) := by simpa using symbol_lt yes
  obtain ⟨tag,equal⟩ := eq_fin_of_lt_nat bound
  refine ⟨tag,equal,?_⟩
  rw [binaryValue_eq,←equal]
  exact (Square.Decoder.sound yes).2.2.2

theorem recognized_binary (tag : Fin 32) (left right : V) :
    recognized (Numerical.binaryValue tag left right) := by
  rw [binaryValue_eq]
  exact Square.Decoder.recognized_binary 32 _ _ _ (by exact_mod_cast tag.isLt)

@[simp] theorem symbol_binary (tag : Fin 32) (left right : V) :
    symbol (Numerical.binaryValue tag left right) = (tag.val : V) := by
  rw [binaryValue_eq]
  exact Square.Decoder.symbol_binary 32 _ _ _ (by exact_mod_cast tag.isLt)

@[simp] theorem first_binary (tag : Fin 32) (left right : V) :
    first (Numerical.binaryValue tag left right) = left := by
  rw [binaryValue_eq]
  exact Square.Decoder.first_binary 32 _ _ _ (by exact_mod_cast tag.isLt)

@[simp] theorem second_binary (tag : Fin 32) (left right : V) :
    second (Numerical.binaryValue tag left right) = right := by
  rw [binaryValue_eq]
  exact Square.Decoder.second_binary 32 _ _ _ (by exact_mod_cast tag.isLt)

theorem recognized_iff (code : V) :
    recognized code ↔ ∃ tag : Fin 32, ∃ left right, code = Numerical.binaryValue tag left right := by
  constructor
  · intro yes
    obtain ⟨tag,_,eq⟩ := decompose yes
    exact ⟨tag,first code,second code,eq⟩
  · rintro ⟨tag,left,right,rfl⟩
    exact recognized_binary tag left right

@[simp] theorem not_recognized_zero : ¬recognized (0 : V) := Square.Decoder.not_recognized_zero 32

theorem unrecognized {code : V} (no : ¬recognized code) :
    symbol code = 0 ∧ first code = 0 ∧ second code = 0 := Square.Decoder.unrecognized no

theorem binary_injective {tag otherTag : Fin 32} {left right otherLeft otherRight : V}
    (same : Numerical.binaryValue tag left right = Numerical.binaryValue otherTag otherLeft otherRight) :
    tag = otherTag ∧ left = otherLeft ∧ right = otherRight := by
  rw [binaryValue_eq,binaryValue_eq,Square.binary_inj] at same
  exact ⟨Fin.ext (by exact_mod_cast same.1),same.2⟩

noncomputable def recognizedDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “code. !Square.Decoder.recognizedDef 32 code”
noncomputable def symbolDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “out code. !Square.Decoder.symbolDef out 32 code”
noncomputable def firstDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “out code. !Square.Decoder.firstDef out 32 code”
noncomputable def secondDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “out code. !Square.Decoder.secondDef out 32 code”

instance recognized_defined : 𝚺ᴬ₀-Predicate (recognized : V → Prop) via recognizedDef :=
  .mk fun v => by simp [recognizedDef,recognized,numeral_eq_natCast]
instance symbol_defined : 𝚺ᴬ₀-Function₁ (symbol : V → V) via symbolDef :=
  .mk fun v => by simp [symbolDef,symbol,numeral_eq_natCast]
instance first_defined : 𝚺ᴬ₀-Function₁ (first : V → V) via firstDef :=
  .mk fun v => by simp [firstDef,first,numeral_eq_natCast]
instance second_defined : 𝚺ᴬ₀-Function₁ (second : V → V) via secondDef :=
  .mk fun v => by simp [secondDef,second,numeral_eq_natCast]

@[definability] instance recognized_definable : 𝚺ᴬ₀-Predicate (recognized : V → Prop) :=
  recognized_defined.to_definable
@[definability] instance symbol_definable : 𝚺ᴬ₀-Function₁ (symbol : V → V) := symbol_defined.to_definable
@[definability] instance first_definable : 𝚺ᴬ₀-Function₁ (first : V → V) := first_defined.to_definable
@[definability] instance second_definable : 𝚺ᴬ₀-Function₁ (second : V → V) := second_defined.to_definable
instance recognized_definable' (Γ n) : Γᴬ_[n+1]-Predicate (recognized : V → Prop) := recognized_definable.of_zero
instance symbol_definable' (Γ n) : Γᴬ_[n+1]-Function₁ (symbol : V → V) := symbol_definable.of_zero
instance first_definable' (Γ n) : Γᴬ_[n+1]-Function₁ (first : V → V) := first_definable.of_zero
instance second_definable' (Γ n) : Γᴬ_[n+1]-Function₁ (second : V → V) := second_definable.of_zero

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.Codes
