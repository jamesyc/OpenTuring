module
public import I0_387.Source.CalculusConfig
public import OpenTuring.Calculus.SevenHead.Books.Basic

@[expose] public section

/-! Every calculus configuration has the same model-internal interpretation
principle. The two designated axioms are the only varying proof obligations. -/
namespace I0_387Native.ArithmeticCalculus
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.SevenHead.Books
open OpenTuring.Calculus.TaggedExpressions (modelCodes)
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem interpret (C : CalculusConfig) {f : V} (proof : C.Prov f)
    (rules : NativeHilbert.Rules (modelCodes (V := V) 4))
    (defined : 𝚺ᴬ_[3]-Predicate[V] rules.Prov) (truth : rules.Prov 0)
    (choice : rules.Prov (C.choiceCode : V)) (rank : rules.Prov (C.rankCode : V)) : rules.Prov f := by
  have old : Prov false (C.choiceCode : V) (C.rankCode : V) f := by
    cases order : C.order
    · simpa only [CalculusConfig.Prov, order] using proof
    · exact (order_iff _ _ _).mpr (by simpa only [CalculusConfig.Prov, order] using proof)
  exact OpenTuring.Calculus.SevenHead.Books.interpret (OpenTuring.Calculus.SevenHead.Books.Arithmetic.lineInduction defined) truth choice rank
    (fun _ _ _ _ _ member => rules.head member)
    (fun _ _ _ left right => rules.bundle left right)
    (fun label _ h => rules.generalize label h) (fun _ _ h k => rules.implies h k) old

end I0_387Native.ArithmeticCalculus
