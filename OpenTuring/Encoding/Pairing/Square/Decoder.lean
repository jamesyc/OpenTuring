module
public import OpenTuring.Encoding.Pairing.Square.Arithmetic

/-! Total, arithmetically definable decoding for a bounded family of tagged
binary constructors. Unrecognized codes receive zero coordinates. The
recognizer, graph formulas and inverse laws hold in arbitrary IΣ₁ models. -/
@[expose] public section
namespace OpenTuring.Encoding.Pairing.Square.Decoder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def recognized (bound code : V) : Prop :=
  ∃ tag < bound, ∃ left < code, ∃ right < code, code = binary tag left right

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem node_exists {bound code : V} (yes : recognized bound code) :
    ∃ node : V × V × V, node.1 < bound ∧ node.2.1 < code ∧ node.2.2 < code ∧
      code = binary node.1 node.2.1 node.2.2 := by
  obtain ⟨tag,ht,left,hl,right,hr,eq⟩ := yes
  exact ⟨(tag,left,right),ht,hl,hr,eq⟩

noncomputable def node (bound code : V) : V × V × V := by
  classical
  exact if yes : recognized bound code then Classical.choose (node_exists yes) else (0,0,0)

noncomputable def symbol (bound code : V) : V := (node bound code).1
noncomputable def first (bound code : V) : V := (node bound code).2.1
noncomputable def second (bound code : V) : V := (node bound code).2.2

theorem sound {bound code : V} (yes : recognized bound code) :
    symbol bound code < bound ∧ first bound code < code ∧ second bound code < code ∧
      code = binary (symbol bound code) (first bound code) (second bound code) := by
  simp only [symbol,first,second,node,dite_eq_left yes]
  exact Classical.choose_spec (node_exists yes)

theorem symbol_lt {bound code : V} (yes : recognized bound code) : symbol bound code < bound := (sound yes).1
theorem first_lt {bound code : V} (yes : recognized bound code) : first bound code < code := (sound yes).2.1
theorem second_lt {bound code : V} (yes : recognized bound code) : second bound code < code := (sound yes).2.2.1

theorem unrecognized {bound code : V} (no : ¬recognized bound code) :
    symbol bound code = 0 ∧ first bound code = 0 ∧ second bound code = 0 := by
  simp [symbol,first,second,node,no]

theorem recognized_binary (bound tag left right : V) (within : tag < bound) :
    recognized bound (binary tag left right) :=
  ⟨tag,within,left,left_lt_binary ..,right,right_lt_binary ..,rfl⟩

theorem inverse (bound tag left right : V) (within : tag < bound) :
    symbol bound (binary tag left right) = tag ∧
    first bound (binary tag left right) = left ∧
    second bound (binary tag left right) = right :=
  binary_inj.mp (sound (recognized_binary bound tag left right within)).2.2.2.symm

@[simp] theorem symbol_binary (bound tag left right : V) (within : tag < bound) :
    symbol bound (binary tag left right) = tag := (inverse bound tag left right within).1
@[simp] theorem first_binary (bound tag left right : V) (within : tag < bound) :
    first bound (binary tag left right) = left := (inverse bound tag left right within).2.1
@[simp] theorem second_binary (bound tag left right : V) (within : tag < bound) :
    second bound (binary tag left right) = right := (inverse bound tag left right within).2.2

theorem recognized_iff (bound code : V) :
    recognized bound code ↔ ∃ tag < bound, ∃ left right, code = binary tag left right := by
  constructor
  · rintro ⟨tag,ht,left,_,right,_,eq⟩
    exact ⟨tag,ht,left,right,eq⟩
  · rintro ⟨tag,ht,left,right,rfl⟩
    exact recognized_binary _ _ _ _ ht

@[simp] theorem not_recognized_zero (bound : V) : ¬recognized bound 0 :=
  fun yes => not_lt_zero (first_lt yes)

@[simp] theorem symbol_zero (bound : V) : symbol bound 0 = 0 := (unrecognized (not_recognized_zero bound)).1
@[simp] theorem first_zero (bound : V) : first bound 0 = 0 := (unrecognized (not_recognized_zero bound)).2.1
@[simp] theorem second_zero (bound : V) : second bound 0 = 0 := (unrecognized (not_recognized_zero bound)).2.2

theorem symbol_iff (out bound code : V) : out = symbol bound code ↔
    (out < bound ∧ ∃ left < code, ∃ right < code, code = binary out left right) ∨
      (¬recognized bound code ∧ out = 0) := by
  constructor
  · rintro rfl
    by_cases yes : recognized bound code
    · obtain ⟨ht,hl,hr,eq⟩ := sound yes
      exact .inl ⟨ht,first bound code,hl,second bound code,hr,eq⟩
    · exact .inr ⟨yes,(unrecognized yes).1⟩
  · rintro (⟨ht,left,_,right,_,rfl⟩ | ⟨no,rfl⟩)
    · exact (symbol_binary bound out left right ht).symm
    · exact (unrecognized no).1.symm

theorem first_iff (out bound code : V) : out = first bound code ↔
    (out < code ∧ ∃ tag < bound, ∃ right < code, code = binary tag out right) ∨
      (¬recognized bound code ∧ out = 0) := by
  constructor
  · rintro rfl
    by_cases yes : recognized bound code
    · obtain ⟨ht,hl,hr,eq⟩ := sound yes
      exact .inl ⟨hl,symbol bound code,ht,second bound code,hr,eq⟩
    · exact .inr ⟨yes,(unrecognized yes).2.1⟩
  · rintro (⟨_,tag,ht,right,_,rfl⟩ | ⟨no,rfl⟩)
    · exact (first_binary bound tag out right ht).symm
    · exact (unrecognized no).2.1.symm

theorem second_iff (out bound code : V) : out = second bound code ↔
    (out < code ∧ ∃ tag < bound, ∃ left < code, code = binary tag left out) ∨
      (¬recognized bound code ∧ out = 0) := by
  constructor
  · rintro rfl
    by_cases yes : recognized bound code
    · obtain ⟨ht,hl,hr,eq⟩ := sound yes
      exact .inl ⟨hr,symbol bound code,ht,first bound code,hl,eq⟩
    · exact .inr ⟨yes,(unrecognized yes).2.2⟩
  · rintro (⟨_,tag,ht,left,_,rfl⟩ | ⟨no,rfl⟩)
    · exact (second_binary bound tag left out ht).symm
    · exact (unrecognized no).2.2.symm

def recognizedDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “bound code. ∃ tag < bound, ∃ left < code, ∃ right < code, !binaryDef code tag left right”

instance recognized_defined : 𝚺ᴬ₀-Relation (recognized : V → V → Prop) via recognizedDef :=
  .mk fun v => by simp [recognizedDef,recognized]

def symbolDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “out bound code. (out < bound ∧ ∃ left < code, ∃ right < code, !binaryDef code out left right) ∨
    (¬!recognizedDef bound code ∧ out = 0)”
def firstDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “out bound code. (out < code ∧ ∃ tag < bound, ∃ right < code, !binaryDef code tag out right) ∨
    (¬!recognizedDef bound code ∧ out = 0)”
def secondDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “out bound code. (out < code ∧ ∃ tag < bound, ∃ left < code, !binaryDef code tag left out) ∨
    (¬!recognizedDef bound code ∧ out = 0)”

instance symbol_defined : 𝚺ᴬ₀-Function₂ (symbol : V → V → V) via symbolDef :=
  .mk fun v => by simpa [symbolDef] using (symbol_iff (v 0) (v 1) (v 2)).symm
instance first_defined : 𝚺ᴬ₀-Function₂ (first : V → V → V) via firstDef :=
  .mk fun v => by simpa [firstDef] using (first_iff (v 0) (v 1) (v 2)).symm
instance second_defined : 𝚺ᴬ₀-Function₂ (second : V → V → V) via secondDef :=
  .mk fun v => by simpa [secondDef] using (second_iff (v 0) (v 1) (v 2)).symm

@[definability] instance recognized_definable : 𝚺ᴬ₀-Relation (recognized : V → V → Prop) :=
  recognized_defined.to_definable
@[definability] instance symbol_definable : 𝚺ᴬ₀-Function₂ (symbol : V → V → V) := symbol_defined.to_definable
@[definability] instance first_definable : 𝚺ᴬ₀-Function₂ (first : V → V → V) := first_defined.to_definable
@[definability] instance second_definable : 𝚺ᴬ₀-Function₂ (second : V → V → V) := second_defined.to_definable
instance recognized_definable' (Γ n) : Γᴬ_[n+1]-Relation (recognized : V → V → Prop) := recognized_definable.of_zero
instance symbol_definable' (Γ n) : Γᴬ_[n+1]-Function₂ (symbol : V → V → V) := symbol_definable.of_zero
instance first_definable' (Γ n) : Γᴬ_[n+1]-Function₂ (first : V → V → V) := first_definable.of_zero
instance second_definable' (Γ n) : Γᴬ_[n+1]-Function₂ (second : V → V → V) := second_definable.of_zero

end OpenTuring.Encoding.Pairing.Square.Decoder
