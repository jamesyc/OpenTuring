module
public import OpenTuring.SetTheory.Choice.ClosedSelection
public import Foundation.FirstOrder.SetTheory.Basic.Model
public import Foundation.FirstOrder.SetTheory.Z.Z
public import Init.SimpLemmas

@[expose] public section

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
namespace OpenTuring.SetTheory.ClosedChoice
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- An extensional predicate for Kuratowski pairs. It describes the
singleton of `x` and the doubleton of `x` and `y` by their members. -/
def pairFormula : SetTheorySemisentence 3 :=
  “p x y. ∀ s, s ∈ p ↔ x ∈ s ∧ (∀ a ∈ s, a = x ∨ a = y)”

def edgeFormula : SetTheorySemisentence 3 := “r x y. ∃ p ∈ r, !pairFormula p x y”

/-- Closed-domain selection expressed in the membership language. -/
def sentence : SetTheorySentence :=
  “∀ r a, ∃ g D, (a ∈ D ∧ (∀ p ∈ g, p ∈ r)) ∧
    ∀ x, (x ∈ D ∧ (∃ z, !edgeFormula r x z)) →
      ∃ y, y ∈ D ∧ (!edgeFormula g x y ∧ ∀ z, !edgeFormula g x z → z = y)”

section RawModel

variable {V : Type*} [SetStructure V]

def IsKuratowskiPairByMembers (p x y : V) : Prop :=
  ∀ s, s ∈ p ↔ x ∈ s ∧ ∀ a ∈ s, a = x ∨ a = y

def Edge (r x y : V) : Prop := ∃ p ∈ r, IsKuratowskiPairByMembers p x y

@[simp] theorem eval_pair (p x y : V) : pairFormula.Evalb ![p, x, y] ↔ IsKuratowskiPairByMembers p x y := by
  simp [pairFormula, IsKuratowskiPairByMembers]

@[simp] theorem eval_edge (r x y : V) : edgeFormula.Evalb ![r, x, y] ↔ Edge r x y := by
  simp [edgeFormula, Edge]

/-- Reading the closed-domain formula requires only the membership
structure, before any recovery of Foundation. -/
theorem models_iff_closed_choice [Nonempty V] :
    V↓[ℒₛₑₜ] ⊧ sentence ↔ OpenTuring.SetTheory.Choice.ClosedSelection (Edge (V := V)) := by
  simp [sentence, models_iff, OpenTuring.SetTheory.Choice.ClosedSelection, subset_def, and_imp]

end RawModel

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

private theorem pair_spec (x y s : V) :
    s ∈ ⟨x, y⟩ₖ ↔ x ∈ s ∧ ∀ a ∈ s, a = x ∨ a = y := by
  simp only [kpair, mem_insert, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro ⟨contains, bounded⟩
    by_cases hasY : y ∈ s
    · right
      apply mem_ext_iff.mpr
      intro a
      simpa using ⟨bounded a, fun h : a = x ∨ a = y => h.elim (· ▸ contains) (· ▸ hasY)⟩
    · left
      apply mem_ext_iff.mpr
      intro a
      simp only [mem_singleton_iff]
      exact ⟨fun h => (bounded a h).resolve_right (fun eq => hasY (eq ▸ h)), (· ▸ contains)⟩

theorem kuratowskiPairByMembers_iff (p x y : V) : IsKuratowskiPairByMembers p x y ↔ p = ⟨x, y⟩ₖ := by
  constructor
  · intro spec
    exact mem_ext_iff.mpr fun s => (spec s).trans (pair_spec x y s).symm
  · rintro rfl
    exact pair_spec x y

@[simp] theorem edge_iff_mem (r x y : V) : Edge r x y ↔ ⟨x, y⟩ₖ ∈ r := by
  simp [Edge, kuratowskiPairByMembers_iff]

theorem models_iff_kuratowski : V↓[ℒₛₑₜ] ⊧ sentence ↔
    OpenTuring.SetTheory.Choice.ClosedSelection (fun (r x y : V) => ⟨x, y⟩ₖ ∈ r) := by
  rw [models_iff_closed_choice]
  simp [OpenTuring.SetTheory.Choice.ClosedSelection]

end OpenTuring.SetTheory.ClosedChoice
