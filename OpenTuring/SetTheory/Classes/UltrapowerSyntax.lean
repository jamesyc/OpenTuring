module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSyntax
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

/-- A proper ultrafilter on the subsets of X that belong to L(X). -/
def constructibleUltrafilterDef : SetTheorySemisentence 2 :=
  “X U. X ∈ U ∧ (∀ A ∈ U, A ⊆ X ∧ !relativeConstructibleDef X A ∧ ¬!isEmpty A) ∧
    (∀ A ∈ U, ∀ B ∈ U, ∃ C ∈ U, C ⊆ A ∧ C ⊆ B) ∧
    (∀ A ∈ U, ∀ B, A ⊆ B → B ⊆ X → !relativeConstructibleDef X B → B ∈ U) ∧
    ∀ A, A ⊆ X → !relativeConstructibleDef X A →
      (A ∈ U ∨ ∃ B ∈ U, ∀ t ∈ X, t ∈ B ↔ t ∉ A)”

def ultrapowerEqDef : SetTheorySemisentence 3 :=
  “U f g. ∃ A ∈ U, ∀ t ∈ A, ∃ y, !atDef f t y ∧ !atDef g t y”

def ultrapowerMemDef : SetTheorySemisentence 3 :=
  “U f g. ∃ A ∈ U, ∀ t ∈ A, ∃ x y, !atDef f t x ∧ !atDef g t y ∧ x ∈ y”


end OpenTuring.SetTheory.Classes
