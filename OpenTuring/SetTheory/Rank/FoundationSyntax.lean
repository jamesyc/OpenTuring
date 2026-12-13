module
public import OpenTuring.SetTheory.Recursion.FoundationSyntax

/-! First-order cumulative rank and ordinal parity formulas. -/
@[expose] public section

namespace OpenTuring.SetTheory.Rank

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion

def levelStepDef : SetTheorySemisentence 2 :=
  f“result history. ∀ z, z ∈ result ↔ ∃ a ∈ !range.dfn history, z ⊆ a”

def cumulativeLevelBlueprint : RecursionBlueprint 0 where
  graph := levelStepDef

def cumulativeLevelDef : SetTheorySemisentence 2 := cumulativeLevelBlueprint.result_dfn

/-- An even ordinal has an even finite tail after zero or a limit. -/
def evenOrdinalDef : SetTheorySemisentence 1 :=
  f“lambda. !IsOrdinal.dfn lambda ∧ ∃ w n chain zero base,
    !isω w ∧ n ∈ w ∧ !isEmpty zero ∧ :Seq chain ∧
    !lh.dfn (!succ.dfn n) chain ∧ !znth.dfn base chain zero ∧
    !znth.dfn lambda chain n ∧ !IsOrdinal.dfn base ∧
    (∀ a ∈ base, ∃ b ∈ base, a ∈ b) ∧
    ∀ i ∈ n, ∃ a b,
      !znth.dfn a chain i ∧ !znth.dfn b chain (!succ.dfn i) ∧ !succ.dfn b (!succ.dfn a)”

end OpenTuring.SetTheory.Rank
