module
public import OpenTuring.Calculus.BinaryImplication.Model
public import OpenTuring.Arithmetic.NativePA.Pairing
public import OpenTuring.ClassicalProof.Arithmetic.Internal.ModelBridge

/-! The raw binary constructors in a Foundation PA model are polynomials.
The factor two in the even constructor removes Cantor pairing's division.
This gives explicit bounded graphs while retaining exact agreement with
the existing arbitrary-model constructors. -/
@[expose] public section
namespace OpenTuring.Calculus.BinaryImplication.NativePA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.NativePA.Pairing
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def atom (left right : V) : V := (left + right) * (left + right + 1) + 2 * left
def imp (left right : V) : V := atom left right + 1

def atomDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma “out left right. out = (left + right) * (left + right + 1) + 2 * left”
def impDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma “out left right. out = (left + right) * (left + right + 1) + 2 * left + 1”

local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

theorem raw_atom (left right : V) :
    (Model.atom (wrap left) (wrap right)).raw = atom left right := by
  change (pairC (PAM V) (wrap right) (wrap left) + pairC (PAM V) (wrap right) (wrap left)).raw = _
  rw [pairC_pam_eq,raw_add,raw_cantor,←two_mul,OpenTuring.Internal.two_mul_cantor]
  unfold atom
  ring

theorem atom_wrap (left right : V) : Model.atom (wrap left) (wrap right) = wrap (atom left right) :=
  PAM.ext (raw_atom left right)

theorem raw_imp (left right : V) :
    (Model.imp (wrap left) (wrap right)).raw = imp left right := by
  change (Model.atom (wrap left) (wrap right)).raw + 1 = _
  rw [raw_atom]
  rfl

theorem imp_wrap (left right : V) : Model.imp (wrap left) (wrap right) = wrap (imp left right) :=
  PAM.ext (raw_imp left right)

instance atom_defined : 𝚺ᴬ₀-Function₂ (atom : V → V → V) via atomDef :=
  .mk fun v => by simp [atomDef,atom]
instance imp_defined : 𝚺ᴬ₀-Function₂ (imp : V → V → V) via impDef :=
  .mk fun v => by simp [impDef,imp,atom]

@[definability] instance atom_definable : 𝚺ᴬ₀-Function₂ (atom : V → V → V) :=
  atom_defined.to_definable
@[definability] instance imp_definable : 𝚺ᴬ₀-Function₂ (imp : V → V → V) :=
  imp_defined.to_definable
instance atom_definable' (Γ n) : Γᴬ_[n+1]-Function₂ (atom : V → V → V) := atom_definable.of_zero
instance imp_definable' (Γ n) : Γᴬ_[n+1]-Function₂ (imp : V → V → V) := imp_definable.of_zero

theorem atom_left_le (left right : V) : left ≤ atom left right := by
  have bound := (leA_pam_iff _ _).mp (Model.atom_left_le (pam_models_PA (M := V)) (wrap left) (wrap right))
  rw [atom_wrap] at bound
  exact wrap_le.mp bound

theorem atom_right_le (left right : V) : right ≤ atom left right := by
  have bound := (leA_pam_iff _ _).mp (Model.atom_right_le (pam_models_PA (M := V)) (wrap left) (wrap right))
  rw [atom_wrap] at bound
  exact wrap_le.mp bound

theorem atom_positive_left (left right : V) (positive : 0 < left) : 0 < atom left right :=
  lt_of_lt_of_le positive (atom_left_le left right)
theorem atom_positive_right (left right : V) (positive : 0 < right) : 0 < atom left right :=
  lt_of_lt_of_le positive (atom_right_le left right)
theorem imp_positive (left right : V) : 0 < imp left right := by simp [imp]

@[simp] theorem atom_zero : atom (0 : V) 0 = 0 := by simp [atom]
@[simp] theorem atom_zero_one : atom (0 : V) 1 = 2 := by simp [atom,one_add_one_eq_two]

end OpenTuring.Calculus.BinaryImplication.NativePA
