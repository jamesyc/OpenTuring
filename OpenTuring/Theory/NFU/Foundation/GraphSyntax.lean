module
public import OpenTuring.Theory.NFU.Foundation.Syntax
public import OpenTuring.Theory.NFU.GraphRaising
public import Foundation.FirstOrder.Tarski.Definability

/-! Fixed first-order formulas for the raw graph-type construction.
All formulas belong to the existing NFU relational signature. Their syntax
contains no selected model parameter and no formula chosen by definability.
Internal well-foundedness quantifies only over represented ambient sets. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder
open OpenTuring.SetTheory.Arithmetic OpenTuring.SetTheory.Membership

instance : language.Mem := ⟨RelationSymbol.member⟩

namespace GraphSyntax

def setDef : Semisentence language 1 := .rel RelationSymbol.set ![#0]
def pairDef : Semisentence language 3 := “a b p. ∀ x, x ∈ p ↔ x = a ∨ x = b”
def singletonDef : Semisentence language 2 := “x y. !pairDef x x y”
def orderedPairDef : Semisentence language 3 :=
  “a b p. ∃ aa ab, !pairDef a a aa ∧ !pairDef a b ab ∧ !pairDef aa ab p”
def graphAtDef : Semisentence language 3 :=
  “r x y. ∃ p, p ∈ r ∧ !orderedPairDef x y p”
def wellFoundedDef : Semisentence language 1 :=
  “r. ∀ source, (∃ x, x ∈ source) →
    ∃ x, x ∈ source ∧ ∀ y, y ∈ source → ¬!graphAtDef r y x”
def backForthDef : Semisentence language 5 :=
  “left right bridge x y.
    (∀ a, !graphAtDef left a x → ∃ b, !graphAtDef right b y ∧ !graphAtDef bridge a b) ∧
    (∀ b, !graphAtDef right b y → ∃ a, !graphAtDef left a x ∧ !graphAtDef bridge a b)”
def bisimulationDef : Semisentence language 3 :=
  “left right bridge. ∀ x y, !graphAtDef bridge x y → !backForthDef left right bridge x y”
def bisimilarDef : Semisentence language 4 :=
  “left right x y. ∃ bridge, !bisimulationDef left right bridge ∧ !graphAtDef bridge x y”

def raiseObjectDef : Nat → Semisentence language 2
  | 0 => “x y. x = y”
  | n+1 => “x y. ∃ z, !(raiseObjectDef n) x z ∧ !singletonDef z y”

def pointedCodeDef : Semisentence language 3 :=
  “r a code. ∃ raised, !(raiseObjectDef 3) a raised ∧ !orderedPairDef r raised code”
def graphClassMemberDef : Semisentence language 3 :=
  “r a code. ∃ other vertex, !wellFoundedDef other ∧
    !bisimilarDef r other a vertex ∧ !pointedCodeDef other vertex code”
def graphTypeDef : Semisentence language 3 :=
  “r a result. !setDef result ∧ ∀ code, code ∈ result ↔ !graphClassMemberDef r a code”
def isGraphTypeDef : Semisentence language 1 :=
  “x. ∃ r a, !wellFoundedDef r ∧ !graphTypeDef r a x”
def graphMembershipDef : Semisentence language 2 :=
  “x y. ∃ r a b, !wellFoundedDef r ∧ !graphAtDef r b a ∧
    !graphTypeDef r b x ∧ !graphTypeDef r a y”
def graphMembershipGraphDef : Semisentence language 1 :=
  “r. !setDef r ∧ ∀ p, p ∈ r ↔ ∃ x y,
    !graphMembershipDef x y ∧ !orderedPairDef x y p”
def graphRaiseDef : Semisentence language 2 :=
  “x y. ∃ r, !graphMembershipGraphDef r ∧ !graphTypeDef r x y”
def graphFixedDef : Semisentence language 1 :=
  “x. !isGraphTypeDef x ∧ !graphRaiseDef x x”

section Basic
variable {V : Type u} [ambient : Tarski.Structure language V] [Tarski.Structure.Eq language V]
local notation "S" => setPredicate ambient
local notation "E" => membership ambient
local instance : _root_.Membership V V := ⟨fun y x => E x y⟩
local instance : Tarski.Structure.Mem language V := ⟨fun _ _ => Iff.rfl⟩

omit [Tarski.Structure.Eq language V] in
theorem set_defines : Defined (fun v : Fin 1 → V => S (v 0)) setDef :=
  .mk fun v => by
    simp [setDef, setPredicate]

theorem pair_defines : Defined (fun v : Fin 3 → V => Pair E (v 0) (v 1) (v 2)) pairDef :=
  .mk fun v => by simp [pairDef, Pair]; rfl

theorem singleton_defines : Defined (fun v : Fin 2 → V => Pair E (v 0) (v 0) (v 1)) singletonDef :=
  .mk fun v => by simp [singletonDef, pair_defines.iff]

theorem orderedPair_defines :
    Defined (fun v : Fin 3 → V => OrderedPair E (v 0) (v 1) (v 2)) orderedPairDef :=
  .mk fun v => by simp [orderedPairDef, OrderedPair, pair_defines.iff]

theorem graphAt_defines : Defined (fun v : Fin 3 → V => At E (v 0) (v 1) (v 2)) graphAtDef :=
  .mk fun v => by simp [graphAtDef, At, orderedPair_defines.iff]; rfl

theorem wellFounded_defines :
    Defined (fun v : Fin 1 → V => InternallyWellFounded E (At E (v 0))) wellFoundedDef :=
  .mk fun v => by simp [wellFoundedDef, InternallyWellFounded, graphAt_defines.iff]; rfl

theorem backForth_defines :
    Defined (fun v : Fin 5 → V =>
      BackForth (At E (v 0)) (At E (v 1)) (At E (v 2)) (v 3) (v 4)) backForthDef :=
  .mk fun v => by simp [backForthDef, BackForth, graphAt_defines.iff]

theorem bisimulation_defines :
    Defined (fun v : Fin 3 → V => Bisimulation (At E (v 0)) (At E (v 1)) (At E (v 2))) bisimulationDef :=
  .mk fun v => by simp [bisimulationDef, Bisimulation, backForth_defines.iff,
    graphAt_defines.iff]

theorem bisimilar_defines :
    Defined (fun v : Fin 4 → V => Bisimilar E (v 0) (v 1) (v 2) (v 3)) bisimilarDef :=
  .mk fun v => by simp [bisimilarDef, Bisimilar, bisimulation_defines.iff,
    graphAt_defines.iff]

end Basic
end GraphSyntax
end OpenTuring.Theory.NFU.Foundation
