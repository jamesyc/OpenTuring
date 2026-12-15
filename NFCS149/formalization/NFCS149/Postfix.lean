module
public import NFCS149.RegisterMacros
public import NFCS149.Calculus
public import OpenTuring.RegisterMachine.CantorStack.Postfix

/-! Bind the reusable postfix compiler to this program's label map
and literal input convention. -/
@[expose] public section
namespace NFCS149.Postfix
open OpenTuring.RegisterMachine OpenTuring.Search.CounterExpressions
open NFCS149.RegisterProgram NFCS149.RegisterMacros
export CantorStack.Postfix (Symbol Script registers token_walk script_walk)

theorem Symbol.token_eq_map (symbol : Symbol) (r b c : Nat) :
    symbol.token r b c = symbol.letter.map (CounterExpr.eval (Calculus.inputs r b c)) := by
  cases symbol <;> rfl

abbrev CodeAt (pc : Nat) (symbol : Symbol) (finish : Nat)
    (execution : Program Register Label := program) : Prop :=
  CantorStack.Postfix.CodeAt label pc symbol finish execution

namespace Script
export CantorStack.Postfix.Script (tokens)

abbrev Code (script : Script) (pc finish : Nat)
    (execution : Program Register Label := program) : Prop :=
  CantorStack.Postfix.Script.Code label script pc finish execution

theorem code_cold {script : Script} {pc finish : Nat} (code : Code script pc finish) :
    Code script pc finish beforeWordProgram :=
  CantorStack.Postfix.Script.code_cold code

end Script
end NFCS149.Postfix
