module

public import OpenTuring.Calculus.RelationEquations
public import OpenTuring.Encoding.Words.Cantor

/-! Numeric tags and word emission for the fixed equational signature. -/

@[expose] public section

open OpenTuring.Encoding.Words OpenTuring.Encoding.Words.Cantor

namespace OpenTuring.Calculus.RelationEquations

def Constant.tag : Constant → Nat
  | .J => 0
  | .D => 1
  | .T => 2  -- Unused by the literal manifest.
  | .S => 3  -- Unused by the literal manifest.
  | .U => 4
  | .E => 5
  | .I => 6

/-- Emit the prefix word, using an independent term word for each variable. -/
def Term.emit {V : Type} (variableWord : V → List Token) :
    Term V → List Token → List Token
  | .var x, tail => variableWord x ++ tail
  | .const c, tail => ⟨0, c.tag⟩ :: tail
  | .neg x, tail => ⟨1, 0⟩ :: x.emit variableWord tail
  | .choice x, tail => ⟨1, 1⟩ :: x.emit variableWord tail
  | .localRel x, tail => ⟨1, 2⟩ :: x.emit variableWord tail
  | .converse x, tail => ⟨1, 3⟩ :: x.emit variableWord tail
  | .nand x y, tail => ⟨2, 0⟩ :: x.emit variableWord (y.emit variableWord tail)
  | .product x y, tail => ⟨2, 1⟩ :: x.emit variableWord (y.emit variableWord tail)
  | .node x y z, tail =>
      ⟨3, 0⟩ :: x.emit variableWord (y.emit variableWord (z.emit variableWord tail))

theorem Term.emit_append {V : Type} (t : Term V) (v : V → List Token)
    (base tail : List Token) : t.emit v (base ++ tail) = t.emit v base ++ tail := by
  induction t generalizing base tail <;>
    simp only [Term.emit, List.append_assoc, List.cons_append, *]

theorem Term.emit_subst {V W : Type} (t : Term V) (σ : V → Term W)
    (v : W → List Token) (tail : List Token) :
    (t.subst σ).emit v tail = t.emit (fun x => (σ x).emit v []) tail := by
  induction t generalizing tail <;> simp only [Term.subst, Term.emit, *]
  case var x => exact (σ x).emit_append v [] tail

theorem code_D : encodeTokens ((Term.const .D : Term Empty).emit Empty.elim []) 0 = 4 := rfl
theorem code_J : encodeTokens ((Term.const .J : Term Empty).emit Empty.elim []) 0 = 1 := rfl

theorem accepting_word {ts : List Token} : encodeTokens ts 0 = 1 ↔ ts = [⟨0, 0⟩] := by
  constructor
  · intro h
    exact encodeTokens_injective (h.trans code_J.symm)
  · rintro rfl
    exact code_J

end OpenTuring.Calculus.RelationEquations
