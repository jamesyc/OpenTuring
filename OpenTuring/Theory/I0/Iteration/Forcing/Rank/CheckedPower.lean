module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.DiagonalAgreement

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (product_surjection)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Y k : V} (d : DiagonalGround Y k)
local notation "A" => ConstructiblePoint Y
local notation "B" => ExtendedPoint Y k

/-- Subsets of the checked old carrier agree even when a condition of
the full forcing has the same rank as the carrier's elements. Check names
are indexed by the carrier; their literal ranks need no bound. -/
theorem DiagonalGround.generic_checked_subsets :
    letI := class_zf Y
    letI := class_zf (extensionBase Y k)
    let e := d.inclusion
    let f := e.toEmbedding
    ∀ {P o one : A}, P ⊆ basePoint Y →
      ∀ (law : Iteration.OrderLaws P o one) (H : GroundGeneric (f P) (Refines (f o))),
      let G := e.restrictGeneric H
      let big := e.map_order_laws law
      let p := check law.2.1 G law.1 one
      let q := check big.2.1 H big.1 (f one)
      ∃ L : MembershipEndEmbedding (GenericExtension law.2.1 G law.1) (GenericExtension big.2.1 H big.1),
        (∀ a : A, L.toEmbedding ((genericNameModel law.2.1 G law.1).val a) =
          (genericNameModel big.2.1 H big.1).val (f a)) ∧ (∀ a : A, L.toEmbedding (p a) = q (f a)) ∧
        ∀ z ⊆ q (f (basePoint Y)), ∃ w, L.toEmbedding w = z := by
  letI := class_zf Y
  letI := class_zf (extensionBase Y k)
  let e := d.inclusion
  let f := e.toEmbedding
  let C := basePoint Y
  have covered (a : B) (sub : a ⊆ f C) : ∃ b : A, f b = a := ⟨⟨a.val,d.subsets a.val ((TransitiveClass.subset_iff _ _).mp sub) a.property⟩,rfl⟩
  obtain ⟨q,qf,qs⟩ := d.presentation.square
  have pairs := e.subset_agreement_image qf qs covered
  dsimp only
  intro P o one small law H
  let G := e.restrictGeneric H
  let big := e.map_order_laws law
  letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
  let M := genericNameModel law.2.1 G law.1
  let N := genericNameModel big.2.1 H big.1
  let q := checkEmbedding big.2.1 H big.1 big.2.2.1 big.2.2.2
  let F := functionGraphOver C (checkName one) (checkName_definable one)
  let names := range F
  have iff (n : A) : n ∈ names ↔ ∃ a ∈ C, n = checkName one a := by
    rw [show names = range F from rfl,mem_range_iff]
    exact exists_congr fun a => functionGraphOver_apply _ _ _ _ _
  have fn : F ∈ names ^ C := functionGraphOver_function _ _ _ _ fun a ha => (iff _).mpr ⟨a,ha,rfl⟩
  obtain ⟨t,tf,to'⟩ := product_surjection fn (show range F = names from rfl) C
  have all := e.subset_agreement_image tf to' pairs
  have sub : names ×ˢ P ⊆ names ×ˢ C := by
    intro z hz
    obtain ⟨n,hn,p,hp,rfl⟩ := mem_prod_iff.mp hz
    exact mem_prod_iff.mpr ⟨n,hn,p,small p hp,rfl⟩
  have subP (a : B) (ha : a ⊆ f P) := covered a (subset_trans ha (e.map_subset small))
  have result := e.extendGeneric_subset_agreement subP law G fun a ha => all a (subset_trans ha (e.map_subset sub))
  dsimp only at result
  rw [show e.extendGeneric subP G = H from e.extendGeneric_restrictGeneric subP H] at result
  obtain ⟨L,values,checks,agree⟩ := result
  have image (a : A) : N.val (f (checkName one a)) = q.toEmbedding (f a) :=
    (values (checkName one a)).symm.trans (checks a)
  have same : N.val (f (names ×ˢ P)) = q.toEmbedding (f C) := by
    apply mem_ext_iff.mpr
    intro z
    rw [e.map_product,N.full_name,q.mem_image_iff]
    constructor
    · rintro ⟨n,hn,eq⟩
      obtain ⟨b,hb,rfl⟩ := (e.mem_image_iff n names).mp hn
      obtain ⟨a,ha,rfl⟩ := (iff b).mp hb
      exact ⟨f a,(e.mem_iff _ _).mpr ha,eq.symm.trans (image a)⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff v C).mp hv
      exact ⟨_,(e.mem_iff _ _).mpr ((iff _).mpr ⟨a,ha,rfl⟩),image a⟩
  exact ⟨L,values,checks,fun z hz => agree z ((congrArg (fun b => z ⊆ b) same).mpr hz)⟩

end OpenTuring.SetTheory.Forcing
