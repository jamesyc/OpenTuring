module
public import OpenTuring.Theory.NFU.Foundation.FixedInterpretation
public import OpenTuring.Theory.NFU.Foundation.RawClasses
public import OpenTuring.SetTheory.Square.FoundationOrderTypeSyntax

/-! Fixed NFU source formulas for the class partition property. Class
variables are raw relation codes. Only set variables are restricted to the
fixed graph domain, so the formulas quantify over every represented class
without claiming a set of all such classes. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.PartitionSyntax
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open GraphSyntax

def ordinalDef : Semisentence language 1 :=
  fixedInterpretation.translate IsOrdinal.dfn

def orderTypeDef : Semisentence language 2 :=
  fixedInterpretation.translate OpenTuring.SetTheory.Order.membershipOrderTypeDef

def ordinalSampleDef : Semisentence language 3 :=
  “e n sample.
    (∀ x, !graphFixedDef x → !graphMembershipDef x sample →
      !ordinalDef x ∧ !rawRelationDef e x x) ∧ !orderTypeDef sample n”

def unboundedDef : Semisentence language 1 :=
  “e. ∀ beta, !graphFixedDef beta → !ordinalDef beta →
    ∃ gamma, !graphFixedDef gamma ∧ !ordinalDef gamma ∧
      !graphMembershipDef beta gamma ∧ !rawRelationDef e gamma gamma”

def colouringDef : Semisentence language 4 :=
  “e f n palette. ∀ sample, !graphFixedDef sample →
    !ordinalSampleDef e n sample → ∃ colour, !graphFixedDef colour ∧
      !graphMembershipDef colour palette ∧ !rawRelationDef f sample colour ∧
        ∀ other, !graphFixedDef other → !graphMembershipDef other palette →
          !rawRelationDef f sample other → other = colour”

def homogeneousDef : Semisentence language 4 :=
  “h f n colour. ∀ sample, !graphFixedDef sample →
    !ordinalSampleDef h n sample → !rawRelationDef f sample colour”

def partitionDef : Semisentence language 1 :=
  “n. ∀ e f palette, !graphFixedDef palette → !unboundedDef e →
    !colouringDef e f n palette → ∃ h colour, !graphFixedDef colour ∧
      !unboundedDef h ∧
        (∀ x, !graphFixedDef x → !rawRelationDef h x x → !rawRelationDef e x x) ∧
          !graphMembershipDef colour palette ∧ !homogeneousDef h f n colour”

end OpenTuring.Theory.NFU.Foundation.PartitionSyntax
