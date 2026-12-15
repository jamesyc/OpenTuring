module
public import OpenTuring.SetTheory.Omega.Algebra

/-! Parity on the host model's natural numbers. The parity bit is an
actual set-coded recursion, with values zero and one. -/
@[expose] public section
namespace OpenTuring.OmegaInterpretation

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def parityBlueprint : NaturalNumberRec.Blueprint 0 where
  zero := “out. !isEmpty out”
  succ := “out previous index. ∀ element, element ∈ out ↔ !isEmpty element ∧ element ∉ previous”

def parityGraph : SetTheorySemisentence 2 := parityBlueprint.resultDef

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def parityConstruction : NaturalNumberRec.Construction V parityBlueprint where
  zero _ := 0
  succ _ _ previous := ({0} : V) \ previous
  zero_defined := .mk fun v => by
    simp [parityBlueprint,zero_def]
  succ_defined := .mk fun v => by
    change parityBlueprint.succ.Evalb v ↔ v 0 = ({0} : V) \ v 1
    rw [mem_ext_iff]
    simp [parityBlueprint,zero_def]

noncomputable def parity (count : V) : V := parityConstruction.result ![] count

theorem parity_defines : ℒₛₑₜ-function₁[V] (parity : V → V) via parityGraph :=
  .mk fun v => by
    simpa [parityGraph,parity,Matrix.empty_eq] using
      (parityConstruction (V := V)).result_defined.iff v

instance parity_defined : ℒₛₑₜ-function₁[V] (parity : V → V) := parity_defines.to_definable

@[simp] theorem parity_zero : parity (0 : V) = 0 := parityConstruction.result_zero _

theorem parity_succ {count : V} (finite : count ∈ (ω : V)) :
    parity (succ count) = ({0} : V) \ parity count := parityConstruction.result_succ _ finite

@[simp] theorem parity_flip_zero : ({0} : V) \ 0 = 1 := by simp [zero_def,one_def]

@[simp] theorem parity_flip_one : ({0} : V) \ 1 = 0 := by simp [zero_def,one_def]

theorem parity_values {count : V} (finite : count ∈ (ω : V)) :
    parity count = 0 ∨ parity count = 1 := by
  refine naturalNumber_induction (fun count => parity count = 0 ∨ parity count = 1)
    (by definability) (by simp only [parity_zero,true_or]) ?_ count finite
  intro index natural previous
  rw [parity_succ natural]
  rcases previous with zero | one
  · right
    simp only [zero,parity_flip_zero]
  · left
    simp only [one,parity_flip_one]

theorem parity_succ_zero_iff {count : V} (finite : count ∈ (ω : V)) :
    parity (succ count) = 0 ↔ parity count = 1 := by
  rw [parity_succ finite]
  rcases parity_values finite with zero | one
  · simp only [zero,parity_flip_zero,SetTheory.one_ne_zero,SetTheory.zero_ne_one]
  · simp only [one,parity_flip_one]

theorem parity_succ_one_iff {count : V} (finite : count ∈ (ω : V)) :
    parity (succ count) = 1 ↔ parity count = 0 := by
  rw [parity_succ finite]
  rcases parity_values finite with zero | one
  · simp only [zero,parity_flip_zero]
  · simp only [one,parity_flip_one,SetTheory.one_ne_zero,SetTheory.zero_ne_one]

theorem parity_succ_succ {count : V} (finite : count ∈ (ω : V)) :
    parity (succ (succ count)) = parity count := by
  rcases parity_values finite with zero | one
  · exact ((parity_succ_zero_iff (ω_succ_closed finite)).mpr
      ((parity_succ_one_iff finite).mpr zero)).trans zero.symm
  · exact ((parity_succ_one_iff (ω_succ_closed finite)).mpr
      ((parity_succ_zero_iff finite).mpr one)).trans one.symm

end OpenTuring.OmegaInterpretation
