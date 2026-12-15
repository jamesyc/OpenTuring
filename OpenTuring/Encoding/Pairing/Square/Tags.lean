module
public import OpenTuring.Encoding.Pairing.Square.Arithmetic

/-! Disjoint even and odd polynomial codes for ordered pairs. The tags
have no logical interpretation. Both coordinates are bounded by the
result, including at zero. -/
@[expose] public section
namespace OpenTuring.Encoding.Pairing.Square.Tags
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {A : Type u} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def evenCode (left right : A) : A := (1+1)*pair left right
def oddCode (left right : A) : A := (1+1)*pair left right+1

theorem pair_le_evenCode (left right : A) : pair left right ≤ evenCode left right := by
  simp [evenCode,add_mul]

theorem evenCode_le_oddCode (left right : A) : evenCode left right ≤ oddCode left right := by
  unfold evenCode oddCode
  simp

theorem evenCode_coordinates (left right : A) : left ≤ evenCode left right ∧ right ≤ evenCode left right :=
  ⟨(left_le left right).trans (pair_le_evenCode left right),(right_le left right).trans (pair_le_evenCode left right)⟩

theorem oddCode_coordinates (left right : A) : left ≤ oddCode left right ∧ right ≤ oddCode left right :=
  ⟨(evenCode_coordinates left right).1.trans (evenCode_le_oddCode left right),
    (evenCode_coordinates left right).2.trans (evenCode_le_oddCode left right)⟩

@[simp] theorem evenCode_inj {left right otherLeft otherRight : A} :
    evenCode left right = evenCode otherLeft otherRight ↔ left = otherLeft ∧ right = otherRight := by
  constructor
  · intro same
    have paired := congrArg (fun value : A => value/2) same
    apply pair_inj.mp
    simpa [evenCode,one_add_one_eq_two] using paired
  · rintro ⟨rfl,rfl⟩
    rfl

@[simp] theorem oddCode_inj {left right otherLeft otherRight : A} :
    oddCode left right = oddCode otherLeft otherRight ↔ left = otherLeft ∧ right = otherRight := by
  constructor
  · intro same
    have paired := congrArg (fun value : A => value/2) same
    apply pair_inj.mp
    simpa only [oddCode,one_add_one_eq_two,two_mul_add_one_div_two] using paired
  · rintro ⟨rfl,rfl⟩
    rfl

theorem evenCode_ne_oddCode (left right otherLeft otherRight : A) :
    evenCode left right ≠ oddCode otherLeft otherRight := by
  intro same
  have parity := congrArg (fun value : A => value%2) same
  simp [evenCode,oddCode,one_add_one_eq_two] at parity

def evenCodeDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “out left right. out = (1+1)*((left+right)*(left+right)+left)”

def oddCodeDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “out left right. out = (1+1)*((left+right)*(left+right)+left)+1”

instance evenCode_defines : 𝚺ᴬ₀-Function₂ (evenCode : A → A → A) via evenCodeDef :=
  .mk fun values => by simp [evenCodeDef,evenCode,pair]

instance oddCode_defines : 𝚺ᴬ₀-Function₂ (oddCode : A → A → A) via oddCodeDef :=
  .mk fun values => by simp [oddCodeDef,oddCode,pair]

omit [A↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem evenCode_defined : 𝚺ᴬ₀-Function₂ (evenCode : A → A → A) := evenCode_defines.to_definable

omit [A↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem oddCode_defined : 𝚺ᴬ₀-Function₂ (oddCode : A → A → A) := oddCode_defines.to_definable

end OpenTuring.Encoding.Pairing.Square.Tags
