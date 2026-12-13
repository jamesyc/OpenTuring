module
public import I0_387.Arithmetic.Stack
public import I0_387.Source.AxiomOrder

@[expose] public section

/-! AX evaluation with arbitrary internal label values. Formula constructors
are kept symbolic, including the reordered conjunction in the 387 source. -/
open OpenTuring.Search.CounterExpressions
namespace I0_387Native.Program
open I0_387.Source
open OpenTuring.Search.CounterExpressions (modelTag)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def axConstructors : AX.Constructors V :=
  ⟨modelTag 4 0,modelTag 4 1,modelTag 4 2,modelTag 4 3,((1 : Nat) : V)⟩

attribute [local irreducible] modelTag
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem ax_fold (a b c x : V) (tail : List V) :
    AX.ax392.foldlM wordStep (⟨a,b,c,x::c::tail⟩ : Values V) =
      some ⟨a,b,c,AX.newBundle axConstructors (AX.factors axConstructors a b c) ::
        AX.reorder (AX.heads axConstructors a b c x) ++ tail⟩ := by rfl

end I0_387Native.Program
