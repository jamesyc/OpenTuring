module
public import OpenTuring.FirstOrder.InternalFreeSubstitution.FormulaBoundVariables
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic

/-! Free-parameter substitution on internally finite sequents. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFreeSubstitution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

variable (L) in
noncomputable def sequent (values offset s : V) : V := by
  letI : 𝚺ᴬ₁-Function₁ (formula L values offset) := by definability
  exact hfsImage (formula L values offset) s

theorem mem_sequent {values offset s p : V} :
    p ∈ sequent L values offset s ↔ ∃ q ∈ s, p = formula L values offset q := by
  let : 𝚺ᴬ₁-Function₁ (formula L values offset) := by definability
  exact mem_hfsImage_iff

namespace Sequents

def imageGraph (graph : 𝚺ᴬ₁.Semisentence 4) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “t values offset s.
    (∀ y ∈' t, ∃ x ∈' s, !graph y values offset x) ∧
    (∀ x ∈' s, ∃ y, !graph y values offset x ∧ y ∈ t)”

theorem image_characterization (f image : V → V → V → V)
    (member : ∀ values offset s p, p ∈ image values offset s ↔
      ∃ q ∈ s, p = f values offset q) (values offset s t : V) :
    t = image values offset s ↔
      (∀ p ∈ t, ∃ q ∈ s, p = f values offset q) ∧
      (∀ q ∈ s, f values offset q ∈ t) := by
  constructor
  · rintro rfl
    exact ⟨fun p h => (member _ _ _ _).mp h,
      fun q h => (member _ _ _ _).mpr ⟨q,h,rfl⟩⟩
  · rintro ⟨left,right⟩
    apply mem_ext
    intro p
    constructor
    · intro h; exact (member _ _ _ _).mpr (left p h)
    · intro h
      obtain ⟨q,hq,rfl⟩ := (member _ _ _ _).mp h
      exact right q hq

theorem image_defined (graph : 𝚺ᴬ₁.Semisentence 4) (f image : V → V → V → V)
    (defined : 𝚺ᴬ₁-Function₃ f via graph)
    (member : ∀ values offset s p, p ∈ image values offset s ↔
      ∃ q ∈ s, p = f values offset q) :
    𝚺ᴬ₁-Function₃ image via imageGraph graph :=
  .mk fun v => by simp [imageGraph,defined.iff,image_characterization f image member]

end Sequents

variable (L) in
noncomputable def sequentGraph : 𝚺ᴬ₁.Semisentence 4 := Sequents.imageGraph (formulaGraph L)

instance sequent_defined : 𝚺ᴬ₁-Function₃ (sequent L : V → V → V → V) via sequentGraph L :=
  Sequents.image_defined _ _ _ formula_defined fun _ _ _ _ => mem_sequent

instance sequent_definable : 𝚺ᴬ₁-Function₃ (sequent L : V → V → V → V) :=
  sequent_defined.to_definable

instance sequent_definable' (Γ n) : Γᴬ_[n+1]-Function₃ (sequent L : V → V → V → V) :=
  sequent_definable.of_sigmaOne

local instance (values offset : V) : 𝚺ᴬ₁-Function₁ (formula L values offset) := by
  definability

theorem formula_mem_sequent {values offset s p : V} (member : p ∈ s) :
    formula L values offset p ∈ sequent L values offset s :=
  app_mem_hfsImage member (f := formula L values offset)

theorem sequent_valid {values s : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsFormulaSet L s) : IsFormulaSet L (sequent L values offset s) := by
  intro p member
  obtain ⟨q,hq,rfl⟩ := mem_sequent.mp member
  exact formula_valid environment offset (formed q hq)

theorem sequent_mono (values offset : V) {s t : V} (sub : s ⊆ t) :
    sequent L values offset s ⊆ sequent L values offset t :=
  hfsImage_subset_of_subset sub (f := formula L values offset)

@[simp] theorem sequent_insert (values offset p s : V) :
    sequent L values offset (insert p s) =
      insert (formula L values offset p) (sequent L values offset s) :=
  mem_hfsImage_insert (f := formula L values offset)

@[simp] theorem sequent_union (values offset s t : V) :
    sequent L values offset (s ∪ t) = sequent L values offset s ∪ sequent L values offset t :=
  mem_hfsImage_union (f := formula L values offset)

@[simp] theorem sequent_empty (values offset : V) :
    sequent L values offset (∅ : V) = ∅ :=
  hfsImage_empty (f := formula L values offset)

-- Flatten two images before comparing the functions on the source sequent.
-- No equality is required on codes outside that sequent.
private theorem image_comp {s y : V} {f g : V → V} :
    (∃ x, (∃ q ∈ s, x = f q) ∧ y = g x) ↔ ∃ q ∈ s, y = g (f q) := by
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,eq⟩
    exact ⟨q,hq,eq⟩
  · rintro ⟨q,hq,eq⟩
    exact ⟨_,⟨q,hq,rfl⟩,eq⟩

private theorem image_congr {s y : V} {f g : V → V}
    (same : ∀ q ∈ s, f q = g q) :
    (∃ q ∈ s, y = f q) ↔ ∃ q ∈ s, y = g q := by
  exact exists_congr fun q => and_congr_right fun hq => by rw [same q hq]

theorem sequent_identity {s : V} (formed : IsFormulaSet L s) : sequent L 0 0 s = s := by
  apply mem_ext
  intro p
  rw [mem_sequent]
  simpa using image_congr (s := s) (y := p) (g := id)
    (f := formula L 0 0) (fun q hq => formula_identity (formed q hq).isUFormula)

theorem sequent_shift {s : V} (formed : IsFormulaSet L s) :
    sequent L 0 1 s = setShift L s := by
  apply mem_ext
  intro p
  simp only [mem_sequent,mem_setShift_iff]
  exact image_congr fun q hq => formula_shift (formed q hq).isUFormula

theorem sequent_of_shift_cons (head tail offset : V) {s : V} (formed : IsFormulaSet L s) :
    sequent L (head ∷ tail) offset (setShift L s) = sequent L tail offset s := by
  apply mem_ext
  intro p
  simp only [mem_sequent,mem_setShift_iff,image_comp]
  exact image_congr fun q hq => formula_of_shift_cons head tail offset (formed q hq).isUFormula

theorem sequent_of_shift_nil (offset : V) {s : V} (formed : IsFormulaSet L s) :
    sequent L 0 offset (setShift L s) = sequent L 0 (offset+1) s := by
  apply mem_ext
  intro p
  simp only [mem_sequent,mem_setShift_iff,image_comp]
  exact image_congr fun q hq => formula_of_shift_nil offset (formed q hq).isUFormula

theorem sequent_lift {values s : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsFormulaSet L s) :
    sequent L (^&0 ∷ termShiftVec L (len values) values) (offset+1) (setShift L s) =
      setShift L (sequent L values offset s) := by
  apply mem_ext
  intro p
  simp only [mem_sequent,mem_setShift_iff,image_comp]
  exact image_congr fun q hq => formula_lift environment offset (formed q hq).isUFormula

end OpenTuring.FirstOrder.InternalFreeSubstitution
