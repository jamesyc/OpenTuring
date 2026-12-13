module
public import I0_387.MacroProgram
meta import I0_387.MacroProgram
public meta import Lean.Elab.Term
public meta import Lean.ToExpr
import all Init.Data.Array.Basic
import all Init.Data.Array.Set
import all Init.Data.Nat.Control
import all Init.Data.Char.Basic
import all Init.Prelude

@[expose] public section
namespace I0_387.MacroProgram
open OpenTuring.RegisterMachine.Observable

private meta instance : Lean.ToExpr (Instr Nat Nat) where
  toTypeExpr := Lean.mkApp2 (Lean.mkConst ``Instr) (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)
  toExpr i := Id.run do
    let c := fun n => Lean.mkApp2 (Lean.mkConst n) (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)
    match i with
    | .inc s p => return Lean.mkApp2 (c ``Instr.inc) (Lean.mkNatLit s) (Lean.mkNatLit p)
    | .dec s z p => return Lean.mkApp3 (c ``Instr.dec) (Lean.mkNatLit s) (Lean.mkNatLit z) (Lean.mkNatLit p)
    | .halt => return c ``Instr.halt

elab "compileTemplates%" : term => pure (Lean.toExpr ((Array.range 128).map fun n => compile (Char.ofNat n)))

/-- Compute the tiny template ROM during elaboration. The single equality
below verifies the entire table against the operator compiler in the kernel. -/
def cachedTemplates : Array (Option (Nat × Code)) := compileTemplates%

theorem cachedTemplates_exact : cachedTemplates = (Array.range 128).map (fun n => compile (Char.ofNat n)) := by
  apply Array.ext (by decide +kernel)
  intro i hc hi
  have lim : i < 128 := by simpa using hi
  rw [Array.getElem_map, Array.getElem_range]
  have sized : ∀ j : Fin 128, cachedTemplates[j.val]? = some (compile (Char.ofNat j.val)) := by
    decide +kernel
  have eq : cachedTemplates[i]? = some (compile (Char.ofNat i)) := sized ⟨i,lim⟩
  rw [Array.getElem?_eq_some_getElem _ _ hc] at eq
  exact Option.some.inj eq

end I0_387.MacroProgram
