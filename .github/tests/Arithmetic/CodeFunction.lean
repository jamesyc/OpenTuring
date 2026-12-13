module
import OpenTuring.Arithmetic.CodeFunction


set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.ZF.Independence.Theory.Craig
  OpenTuring.Calculus.SevenHead.Internal.Tait.Instance OpenTuring.Calculus.CGB2.Certificates.Theory

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (f : CodeFunction) (x : V) :
    (CodeFunction.comp CodeFunction.identity f).f V x = f.f V x := rfl
