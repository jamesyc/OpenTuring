module
public import I0_387.Source.CounterMacros

/-! Row predicates checked by the actual letter routes, and their
interpretation as layout witnesses shared by both execution proofs. -/
@[expose] public section
namespace I0_387.Source.CounterMacros
open OpenTuring.RegisterMachine.Observable OpenTuring.Encoding.Pairing.Cantor

def code (c : Char) : Program Nat Nat := fun pc => do
  let (_,rows) ← MacroProgram.compile c
  rows[pc]?

def pairSlots : Slots := ⟨⟨1,6,7⟩, by decide, by decide, by decide⟩
def splitSlots : Slots := ⟨⟨2,6,7⟩, by decide, by decide, by decide⟩

def pairRows (c : Char) (h e : Nat) : Prop :=
  let p := code c
  p h = some (.dec 6 (h+4) (h+6)) ∧ p (h+6) = some (.inc 1 (h+5)) ∧
  p (h+5) = some (.inc 7 h) ∧ p (h+4) = some (.dec 1 e (h+2)) ∧
  p (h+2) = some (.dec 1 (h+1) (h+3)) ∧ p (h+3) = some (.inc 6 (h+2)) ∧ p (h+1) = some (.inc 7 h)

instance (c h e) : Decidable (pairRows c h e) := by unfold pairRows; infer_instance

def pairRows.layout {c h e} (ok : pairRows c h e) : PairLayout (code c) pairSlots h e := by
  obtain ⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆⟩ := ok
  exact ⟨h+6,h+5,h+4,h+2,h+3,h+1,r₀,r₁,r₂,r₃,r₄,r₅,r₆⟩

def splitRows (c : Char) (h : Nat) : Prop :=
  let p := code c
  p h = some (.dec 2 (h-2) (h+4)) ∧ p (h+4) = some (.inc 7 (h+3)) ∧
  p (h+3) = some (.dec 6 (h+1) h) ∧ p (h+1) = some (.dec 7 h (h+2)) ∧ p (h+2) = some (.inc 6 (h+1))

instance (c h) : Decidable (splitRows c h) := by unfold splitRows; infer_instance

def splitRows.layout {c h} (ok : splitRows c h) : SplitLayout (code c) splitSlots h (h-2) := by
  obtain ⟨r₀,r₁,r₂,r₃,r₄⟩ := ok
  exact ⟨h+4,h+3,h+1,h+2,r₀,r₁,r₂,r₃,r₄⟩

end I0_387.Source.CounterMacros
