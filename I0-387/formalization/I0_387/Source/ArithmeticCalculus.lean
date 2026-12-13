module
public import OpenTuring.Calculus.SevenHead.Books.Arithmetic
public import I0_387.Source.NativeRules
public import I0_387.Source.ArithmeticPredicate
public import I0_387.Source.CodedAX

@[expose] public section

/-! The concrete arithmetic proof books for either AX order and any two
distinguished axioms. All indices and all formula parameters belong to the
arithmetic model. Substitution therefore covers internally nonstandard books. -/
open OpenTuring.Search.CounterExpressions
namespace I0_387Native.ArithmeticCalculus
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0_387 I0_387.Source OpenTuring.Calculus.SevenHead.Books
open OpenTuring.Calculus.TaggedExpressions (modelCodes)
open OpenTuring.Search.CounterExpressions (modelTag)
open OpenTuring.Calculus.SevenHead.Books.Arithmetic (sequences)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable abbrev constructors : AX.Constructors V := NativeRules.constructors (modelCodes 4)
noncomputable abbrev Prov (order : Bool) (choice rank : V) :=
  CodedAX.Prov sequences constructors order choice rank

theorem from_derives {order : Bool} {choice rank f : V}
    (proof : Source.Derives constructors 0 choice rank order f) : Prov order choice rank f := by
  induction proof with
  | zero => exact Proves.single .truth
  | choiceAx => exact Proves.single .firstAxiom
  | rankAx => exact Proves.single .secondAxiom
  | head a b c x h => exact Proves.single (.head a b c x _ h)
  | guard a b c ha hb => exact Proves.single (.bundle a b c ha hb)
  | gen a _ ih => exact ih.gen a
  | mp _ _ h₁ h₂ => exact h₁.mp h₂

noncomputable def rules (order : Bool) (choice rank : V) : NativeHilbert.Rules (modelCodes (V := V) 4) where
  Prov := Prov order choice rank
  implies := Proves.mp
  generalize label {_f} proof := proof.gen label
  head member := from_derives ((NativeRules.rules (modelCodes 4) 0 choice rank order).head member)
  bundle ca cb := from_derives ((NativeRules.rules (modelCodes 4) 0 choice rank order).bundle ca cb)

private theorem lineInduction (order : Bool) (choice rank : V) :
    LineInduction sequences (Prov order choice rank) :=
  OpenTuring.Calculus.SevenHead.Books.Arithmetic.lineInduction ((ArithmeticPredicate.prov_defined order choice rank).of_lt (by decide))

theorem order_iff (choice rank f : V) :
    Prov false choice rank f ↔ Prov true choice rank f :=
  CodedAX.order_iff sequences constructors choice rank f 
    (fun order => lineInduction order choice rank)

theorem substitute {src dst : Bool} {choice rank choice' rank' f : V}
    (choiceProof : Prov dst choice' rank' choice) (rankProof : Prov dst choice' rank' rank)
    (proof : Prov src choice rank f) : Prov dst choice' rank' f :=
  CodedAX.substitute sequences constructors (lineInduction dst choice' rank')
    choiceProof rankProof proof

end I0_387Native.ArithmeticCalculus
