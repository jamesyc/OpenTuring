module
public import OpenTuring.Logic.Membership

/-! The membership-language presentation of a self-coded graph movement property. -/

@[expose] public section
namespace OpenTuring.SetTheory.Graph
open OpenTuring.Logic.Membership

universe u
variable {α : Type u}

/-- The carrier-sensitive five-membership edge decoder. -/
def Decoded (mem : α → α → Prop) (G S x y : α) : Prop :=
  ∃ p t, mem p S ∧ mem x p ∧ mem t p ∧ mem y t ∧ ¬mem t G

/-- The semantic meaning of the selected graph sentence; no cardinal claim is
part of this definition.  The other input `y` is deliberately unbounded. -/
def GraphSentenceMeaning (mem : α → α → Prop) : Prop :=
  ∃ a, ∀ G, ∃ H,
    (∀ x, mem x G → ∃ u, mem u G ∧ Decoded mem G H x u ∧
      ∀ v, mem v G → ∀ y,
        Decoded mem G H y v → Decoded mem G G x y → Decoded mem G G u v) ∧
    ∃ z, mem z a ∧ ¬Decoded mem G H z z

/-- A formula for `Decoded`, with two fresh existentially bound variables. -/
def decodedFormula (g s x y : Nat) : Formula :=
  .ex (.ex (
    .and (.mem 1 (s + 2))
      (.and (.mem (x + 2) 1)
        (.and (.mem 0 1)
          (.and (.mem (y + 2) 0) (Neg (.mem 0 (g + 2))))))))

theorem eval_decodedFormula (mem : α → α → Prop) (s : Nat → α)
    (g r x y : Nat) :
    eval mem (decodedFormula g r x y) s ↔
      Decoded mem (s g) (s r) (s x) (s y) := by
  rfl

/-- The selected graph sentence in the shared membership language. -/
def graphSentence : Formula :=
  .ex (.all (.ex (.and
    (.all (.imp (.mem 0 2)
      (.ex (.and (.mem 0 3)
        (.and (decodedFormula 3 2 1 0)
          (.all (.imp (.mem 0 4)
            (.all (.imp (decodedFormula 5 4 0 1)
              (.imp (decodedFormula 5 5 3 0)
                (decodedFormula 5 5 2 1)))))))))))
    (.ex (.and (.mem 0 3) (Neg (decodedFormula 2 1 0 0)))))))

theorem graphSentence_closed : Closed graphSentence := by
  exact (checkBound_sound graphSentence 0).mp (by decide)

/-- An assignment-independent reading of the exact displayed graph sentence. -/
theorem eval_graphSentence (mem : α → α → Prop) (s : Nat → α) :
    eval mem graphSentence s ↔ GraphSentenceMeaning mem := by
  rfl

end OpenTuring.SetTheory.Graph
