module
public import OpenTuring.SetTheory.Classes.EndEmbeddingStages
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Reduction
public import OpenTuring.SetTheory.Forcing.CheckEmbedding

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Forcing OpenTuring.FirstOrder.MembershipFragment
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- On each old stage, every point in its check name comes from that
stage. Consequently this particular sentence is absolute in both
directions with the *ground* carrier as parameter. -/
theorem check_bad_stage_iff (j : MembershipEndEmbedding V M) (S W C γ : V) :
    StageHasBadRule (j.toEmbedding W) (j.toEmbedding C) (j.toEmbedding γ) (j.toEmbedding S) ↔
      StageHasBadRule W C γ S := by
  let A := Domain (fun x y : V => x ∈ y) S
  let T := Domain (fun x y : M => x ∈ y) (j.toEmbedding S)
  let f (x : A) : T := ⟨j.toEmbedding x.val,(j.mem_iff _ _).mpr x.property⟩
  have onto : Function.Surjective f := by
    intro t
    obtain ⟨x,hx,eq⟩ := (j.mem_image_iff t.val S).mp t.property
    exact ⟨⟨x,hx⟩,Subtype.ext eq.symm⟩
  have one : Function.Injective f := fun x y same => Subtype.ext (j.toEmbedding.injective (congrArg Subtype.val same))
  let e := Equiv.ofBijective f ⟨one,onto⟩
  have mem (x y : A) : domainMem S x y ↔ domainMem (j.toEmbedding S) (e x) (e y) := (j.mem_iff _ _).symm
  let φ := lower badRuleDef id Empty.elim
  have transfer (w c g : A) : φ.eval (domainMem S) ![w,c,g] ↔ φ.eval (domainMem (j.toEmbedding S)) ![e w,e c,e g] := by
    have h := OpenTuring.FirstOrder.MembershipFragment.Formula.eval_equiv e _ _ mem φ ![w,c,g]
    simpa only [Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const] using h
  constructor
  · rintro ⟨w,c,g,hw,hc,hg,bad⟩
    obtain ⟨a,rfl⟩ := e.surjective w
    obtain ⟨b,rfl⟩ := e.surjective c
    obtain ⟨d,rfl⟩ := e.surjective g
    exact ⟨a,b,d,j.toEmbedding.injective hw,j.toEmbedding.injective hc,j.toEmbedding.injective hg,(transfer a b d).mpr bad⟩
  · rintro ⟨w,c,g,hw,hc,hg,bad⟩
    exact ⟨e w,e c,e g,congrArg j.toEmbedding hw,congrArg j.toEmbedding hc,congrArg j.toEmbedding hg,(transfer w c g).mp bad⟩

/-- Cramer 3.3 may produce the smaller index only in the collapse
extension. Ordinal preservation and stage absoluteness recover the bad
sentence in a ground stage, without recovering an embedding as a ground
set or requiring a fixed offending rule. -/
theorem descend_reflected_bad_stage (j : MembershipEndEmbedding V M)
    (ordinals : ∀ ξ : Ordinal M, ∃ α : Ordinal V, j.toEmbedding α.val = ξ.val)
    {W C γ : V} (transitive : IsTransitive C)
    (found : ∃ ξ : Ordinal M, StageHasBadRule (j.toEmbedding W) (j.toEmbedding C) (j.toEmbedding γ)
      (relativeConstructibleStage (j.toEmbedding C) ξ.val)) :
    ∃ α : Ordinal V, StageHasBadRule W C γ (relativeConstructibleStage C α.val) := by
  obtain ⟨ξ,bad⟩ := found
  obtain ⟨α,idx⟩ := ordinals ξ
  rw [← idx,← OpenTuring.SetTheory.MembershipEndEmbedding.map_relative_stage j C transitive α] at bad
  exact ⟨α,(check_bad_stage_iff j _ _ _ _).mp bad⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
