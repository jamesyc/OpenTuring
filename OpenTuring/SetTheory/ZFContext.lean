module
public import OpenTuring.Arithmetic.OmegaZF
public import OpenTuring.Arithmetic.OmegaSquare
public import OpenTuring.Theory.ZF.Foundation.Models.ZF

open OpenTuring.Logic.Membership
@[expose] public section

/-! A choice-free context for the shared set constructions, on the original
membership relation of any ZF model. -/
namespace OpenTuring.Logic.FirstOrder.ZFModel
open OpenTuring.SquareRepresentation Expanded
variable {V : Type} {E : V → V → Prop}

noncomputable abbrev context (h : ZFModel E) (inhabited : Nonempty V) :
    SquareContext (ClassRelation.algebra E (fun _ _ => False)) V :=
  (GuardedArithmeticModel.ofZF h).squareContext inhabited

@[simp] theorem context_mem (h : ZFModel E) (inhabited : Nonempty V) :
    (h.context inhabited).mem = E := rfl

end OpenTuring.Logic.FirstOrder.ZFModel

namespace OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The adapter asks only for ZF; no object-theoretic Choice instance is built. -/
noncomputable def zfContext :=
  ZFModel.context (OpenTuring.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid V)
    (inferInstance : Nonempty V)

@[simp] theorem zfContext_mem : (zfContext (V := V)).mem = fun x y : V => x ∈ y := rfl

end OpenTuring.SetTheory
