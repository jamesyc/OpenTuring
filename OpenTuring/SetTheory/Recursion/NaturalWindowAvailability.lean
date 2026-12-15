module
public import OpenTuring.SetTheory.Recursion.NaturalWindows

/-! Readback of signed positions in a full represented natural-number window.
The window is contained in the actual sequence domain, including when its
center and length are nonstandard members of the model's omega. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.NaturalWindows
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem Agree.refl (placement : V) (radius center : N)
    (length : lh placement ∈ (ω : V)) (space : radius ≤ center)
    (endpoint : (center+radius).val ∈ lh placement) :
    Agree placement placement radius center center where
  leftLength := length
  rightLength := length
  leftSpace := space
  rightSpace := space
  leftEnd := endpoint
  rightEnd := endpoint
  levels source target _ aligned := by
    have same : source = target := add_right_cancel aligned
    rw [same]

theorem shift_mem_window (placement : V) (radius center : N)
    (length : lh placement ∈ (ω : V)) (space : radius ≤ center)
    (endpoint : (center+radius).val ∈ lh placement) (offset : Int)
    (magnitude : (offset.natAbs : N) ≤ radius) :
    NaturalOffsets.shift offset center.val ∈ lh placement :=
  ((Agree.refl placement radius center length space endpoint).shift_entries magnitude).1

end OpenTuring.SetTheory.Recursion.NaturalWindows
