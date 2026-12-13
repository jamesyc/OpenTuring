module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.Rank.RankForcingGround
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.GenericSubsetAgreement

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf)

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
section Subclass

variable {P Q : V → Prop} [TransitiveClass P] [TransitiveClass Q]

@[expose] def diagonalSubclass (included : ∀ {x}, P x → Q x) :
    MembershipEndEmbedding (Subtype P) (Subtype Q) where
  toFun x := ⟨x.val, included x.property⟩
  inj' := fun _ _ eq => Subtype.ext (congrArg (fun y : Subtype Q => y.val) eq)
  mem_image y x := ⟨fun hx => ⟨⟨y.val,TransitiveClass.mem x.property hx⟩,hx,rfl⟩,
    fun ⟨_,hx,eq⟩ => eq.symm ▸ hx⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem diagonalSubclass_val (included : ∀ {x}, P x → Q x) (x : Subtype P) :
    ((diagonalSubclass included).toEmbedding x).val = x.val := rfl

end Subclass

variable {Y k : V} (d : DiagonalGround Y k)
local notation "A" => ConstructiblePoint Y
local notation "B" => ExtendedPoint Y k

/-- Inclusion of the constructible ground in the model obtained by
adjoining the normalized diagonal. -/
@[expose] def DiagonalGround.inclusion : MembershipEndEmbedding A B :=
  diagonalSubclass (fun {_} => extension_contains_class d.transitive k)

theorem DiagonalGround.inclusion_value (x : A) :
    (d.inclusion.toEmbedding x).val = x.val :=
  diagonalSubclass_val (fun {_} => extension_contains_class d.transitive k) x

include d in
/-- Every subset of the carrier in the normalized outer model belongs
to that model's own constructible class on the carrier. -/
theorem DiagonalGround.internal_subsets :
    letI := class_zf (extensionBase Y k)
    let C : ExtendedPoint Y k := ⟨Y,extension_has_base Y k⟩
    ∀ a ⊆ C, RelativeConstructible C a := by
  letI := class_zf (extensionBase Y k)
  let C : ExtendedPoint Y k := ⟨Y,extension_has_base Y k⟩
  dsimp only
  intro a sub
  exact (TransitiveClass.constructible_iff C d.transitive (OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase Y k)) a).mpr
    (d.subsets a.val ((TransitiveClass.subset_iff a C).mp sub) a.property)

end OpenTuring.SetTheory.Forcing
