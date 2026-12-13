module
public import OpenTuring.SetTheory.Classes.UltrapowerSyntax
public import OpenTuring.SetTheory.Rank.FoundationSyntax

/-! The proper ultrapower formulation of I₀. A value of the ultrapower
is represented by a set of representatives closed under predecessors modulo
the measure. The embedding is checked on set stages of L(V_{λ+1}).

See Schlutzenberg, *On the consistency of ZF with an elementary embedding
from V_{λ+2} into V_{λ+2}*, Definition 2.7 and Proposition 3.5. -/
@[expose] public section

open OpenTuring.SetTheory.Rank (cumulativeLevelDef)

open OpenTuring.SetTheory.Classes (relativeConstructibleStageDef relativeConstructibleDef)
open OpenTuring.SetTheory.Coding.FormulaWords (preservesSatisfactionDef)
open OpenTuring.SetTheory.Graphs (atDef)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Rank

def constructibleFunctionDef : SetTheorySemisentence 2 :=
  “X f. !relativeConstructibleDef X f ∧ ∃ values,
    !range.dfn values f ∧ !functionGraph f values X ∧ ∀ y ∈ values, !relativeConstructibleDef X y”

def ultrapowerValueDef : SetTheorySemisentence 4 :=
  “X U f y. ∃ representatives values collapse,
    f ∈ representatives ∧ !atDef collapse f y ∧ !IsTransitive.dfn values ∧
    !functionGraph collapse values representatives ∧ !range.dfn values collapse ∧
    (∀ g ∈ representatives, !constructibleFunctionDef X g) ∧
    (∀ g ∈ representatives, ∀ h ∈ representatives, ∀ u v,
      !atDef collapse g u → !atDef collapse h v →
        ((u = v ↔ !ultrapowerEqDef U g h) ∧ (u ∈ v ↔ !ultrapowerMemDef U g h))) ∧
    ∀ g ∈ representatives, ∀ h, !constructibleFunctionDef X h → !ultrapowerMemDef U h g →
      ∃ representative ∈ representatives, !ultrapowerEqDef U h representative”

def realizesUltrapowerDef : SetTheorySemisentence 2 :=
  “X U.
    (∀ f, !constructibleFunctionDef X f → ∃! y, !relativeConstructibleDef X y ∧ !ultrapowerValueDef X U f y) ∧
    (∀ y, !relativeConstructibleDef X y → ∃ f, !constructibleFunctionDef X f ∧ !ultrapowerValueDef X U f y) ∧
    ∀ f g, !constructibleFunctionDef X f → !constructibleFunctionDef X g → ∀ y z,
      !ultrapowerValueDef X U f y → !ultrapowerValueDef X U g z →
        (!relativeConstructibleDef X y ∧ !relativeConstructibleDef X z ∧
          (y = z ↔ !ultrapowerEqDef U f g) ∧ (y ∈ z ↔ !ultrapowerMemDef U f g))”

def ultrapowerEmbeddingDef : SetTheorySemisentence 4 :=
  “X U x y. !relativeConstructibleDef X x ∧ ∃ f, !constructibleFunctionDef X f ∧
    (∀ t ∈ X, !atDef f t x) ∧ !ultrapowerValueDef X U f y”

def ultrapowerRestrictionDef : SetTheorySemisentence 5 :=
  “X U source target graph. !functionGraph graph target source ∧
    ∀ x ∈ source, ∀ y, !atDef graph x y ↔ !ultrapowerEmbeddingDef X U x y”

def elementaryOnConstructibleStagesDef : SetTheorySemisentence 2 :=
  “X U. ∀ a, !IsOrdinal.dfn a → ∃ b source target graph,
    !IsOrdinal.dfn b ∧ !ultrapowerEmbeddingDef X U a b ∧
    !relativeConstructibleStageDef source X a ∧ !relativeConstructibleStageDef target X b ∧
    !ultrapowerEmbeddingDef X U source target ∧ !ultrapowerRestrictionDef X U source target graph ∧
    !preservesSatisfactionDef source target graph”

/-- The ultrapower embedding fixes λ, moves κ < λ, and has its V_λ restriction in L(V_{λ+1}). -/
def properUltrapowerSentence : SetTheorySentence :=
  “∃ lambda kappa lower X U graph,
    !evenOrdinalDef lambda ∧ !IsOrdinal.dfn kappa ∧ kappa ∈ lambda ∧
    !cumulativeLevelDef lower lambda ∧ (∃ upper, !succ.dfn upper lambda ∧ !cumulativeLevelDef X upper) ∧
    !constructibleUltrafilterDef X U ∧ !realizesUltrapowerDef X U ∧
    !ultrapowerEmbeddingDef X U X X ∧ !ultrapowerEmbeddingDef X U lambda lambda ∧
    ¬!ultrapowerEmbeddingDef X U kappa kappa ∧
    (∀ a ∈ kappa, !ultrapowerEmbeddingDef X U a a) ∧
    !ultrapowerRestrictionDef X U lower lower graph ∧ !relativeConstructibleDef X graph ∧
    !elementaryOnConstructibleStagesDef X U”

end OpenTuring.Theory.I0
