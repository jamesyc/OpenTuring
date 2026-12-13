module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.SetTheory.Classes.EndEmbeddingWords
public import OpenTuring.SetTheory.Forcing.Rank.ValueGraph

public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (H : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable (j : MembershipEndEmbedding V M) {F : M}
variable (filter : ∀ z : M, z ∈ F ↔ ∃ p : V, H.holds p ∧ z = j.toEmbedding p)
local notation "f" => j.toEmbedding

private def Child (H : GroundGeneric Q (Refines order)) (u a : V) : Prop :=
  ∃ p : V, H.holds p ∧ (⟨u,p⟩ₖ : V) ∈ a

include filter in
private theorem active_check (a : V) (z : M) :
    ActiveChild F z (f a) ↔ ∃ u : V, Child H u a ∧ z = f u := by
  constructor
  · rintro ⟨p,hp,hit⟩
    obtain ⟨q,hq,rfl⟩ := (filter p).mp hp
    obtain ⟨t,ht,same⟩ := (j.mem_image_iff _ _).mp hit
    have fst : z = f (kpair.π₁ t) := by
      have h := congrArg kpair.π₁ same
      simpa only [kpair.π₁_kpair,← j.map_pi1] using h
    refine ⟨_,⟨q,hq,?_⟩,fst⟩
    exact (j.edge_iff a _ _).mp (fst ▸ hit)
  · rintro ⟨u,⟨p,hp,hit⟩,rfl⟩
    exact ⟨f p,(filter _).mpr ⟨p,hp,rfl⟩,(j.edge_iff a u p).mpr hit⟩

include filter in
private theorem evaluated_members (a : V) (z : M) :
    z ∈ nameValue F (f a) ↔ ∃ u, Child H u a ∧ z = nameValue F (f u) := by
  rw [mem_nameValue]
  constructor
  · rintro ⟨y,hit,rfl⟩
    obtain ⟨u,child,rfl⟩ := (active_check H j filter a y).mp hit
    exact ⟨u,child,rfl⟩
  · rintro ⟨u,h,rfl⟩
    exact ⟨f u,(active_check H j filter a _).mpr ⟨u,h,rfl⟩,rfl⟩

private theorem quotient_members (a : V) (z : GenericExtension trans H refl) :
    z ∈ (genericNameModel trans H refl).val a ↔ ∃ u, Child H u a ∧ z = (genericNameModel trans H refl).val u := by
  rw [(genericNameModel trans H refl).members]
  constructor
  · rintro ⟨u,p,hit,hp,rfl⟩
    exact ⟨u,⟨p,hp,hit⟩,rfl⟩
  · rintro ⟨u,⟨p,hp,hit⟩,rfl⟩
    exact ⟨u,p,hit,hp,rfl⟩

include filter in
/-- The bounded equality diagram of the small generic extension is
definable from the checked forcing table and the projected filter. -/
private theorem equality_diagram (W : V) :
    ∃ R : M → M → Prop, (ℒₛₑₜ-relation[M] R) ∧ ∀ a ∈ W, ∀ b ∈ W,
      R (f a) (f b) ↔ (genericNameModel trans H refl).val a = (genericNameModel trans H refl).val b := by
  let E (v p : V) := ForcesEqual Q order p (kpair.π₁ v) (kpair.π₂ v)
  have defE : ℒₛₑₜ-relation[V] E := by
    have d := force_rel Q order
    unfold E
    exact DefinableRel₃.comp (P := fun x y p => ForcesEqual Q order p x y)
      (DefinableFunction₁.comp (F := kpair.π₁) (DefinableFunction.projection 0))
      (DefinableFunction₁.comp (F := kpair.π₂) (DefinableFunction.projection 0)) (DefinableFunction.projection 1)
  let T := boundedRelationGraph (W ×ˢ W) Q E defE
  let reads (T' : M) (x y : M) := ∃ p ∈ F, (⟨(⟨x,y⟩ₖ : M),p⟩ₖ : M) ∈ T'
  have defined (T' : M) : ℒₛₑₜ-relation[M] (reads T') := by clear filter; unfold reads; definability
  refine ⟨reads (f T),defined _,fun a ha b hb => ?_⟩
  have bounded : (⟨a,b⟩ₖ : V) ∈ W ×ˢ W := mem_prod_iff.mpr ⟨a,ha,b,hb,rfl⟩
  have reading (p : V) : (⟨(⟨a,b⟩ₖ : V),p⟩ₖ : V) ∈ T ↔ p ∈ Q ∧ ForcesEqual Q order p a b := by
    simp only [T,boundedRelationGraph_reads,bounded,true_and,E,kpair.π₁_kpair,kpair.π₂_kpair]
  constructor
  · rintro ⟨v,hv,hit⟩
    obtain ⟨p,hp,rfl⟩ := (filter v).mp hv
    rw [← j.map_kpair] at hit
    exact Quotient.sound ((nameSetoid_rel_iff trans H refl a b).mpr ⟨p,hp,((reading p).mp ((j.edge_iff T _ _).mp hit)).2⟩)
  · intro eq
    obtain ⟨p,hp,force⟩ := (nameSetoid_rel_iff trans H refl a b).mp (Quotient.exact eq)
    exact ⟨f p,(filter _).mpr ⟨p,hp,rfl⟩,j.map_kpair a b ▸ (j.edge_iff T _ _).mpr ((reading p).mpr ⟨H.condition _ hp,force⟩)⟩

private def Match {A : Type} (C R : A → A → Prop) (a b : A) : Prop :=
  (∀ u, C u a → ∃ v, C v b ∧ R u v) ∧ (∀ v, C v b → ∃ u, C u a ∧ R u v)

private theorem match_congr {A : Type} {C R S : A → A → Prop} {a b : A}
    (same : ∀ u, C u a → ∀ v, C v b → (R u v ↔ S u v)) : Match C R a b ↔ Match C S a b := by
  have move {P T : A → A → Prop} (law : ∀ u, C u a → ∀ v, C v b → P u v → T u v)
      (h : Match C P a b) : Match C T a b := by
    constructor
    · intro u hu
      obtain ⟨v,hv,r⟩ := h.1 u hu
      exact ⟨v,hv,law u hu v hv r⟩
    · intro v hv
      obtain ⟨u,hu,r⟩ := h.2 v hv
      exact ⟨u,hu,law u hu v hv r⟩
  exact ⟨move (fun u hu v hv => (same u hu v hv).mp),move (fun u hu v hv => (same u hu v hv).mpr)⟩

private theorem equal_iff_match {A N : Type} [SetStructure N] (v : A → N) (C : A → A → Prop)
    (ext : ∀ x y : N, (∀ z, z ∈ x ↔ z ∈ y) → x = y)
    (members : ∀ a z, z ∈ v a ↔ ∃ u, C u a ∧ z = v u) (a b : A) :
    v a = v b ↔ Match C (fun u w => v u = v w) a b := by
  constructor
  · intro eq
    have side {a b : A} (h : v a = v b) (u : A) (hu : C u a) :=
      (members b (v u)).mp (h ▸ (members a (v u)).mpr ⟨u,hu,rfl⟩)
    exact ⟨side eq,fun w hw => (side eq.symm w hw).imp fun u h => ⟨h.1,h.2.symm⟩⟩
  · intro h
    apply ext
    intro z
    rw [members,members]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact h.1 u hu
    · rintro ⟨w,hw,rfl⟩
      exact (h.2 w hw).imp fun u h => ⟨h.1,h.2.symm⟩

include filter in
theorem intermediate_value_eq (x y : V) :
    (genericNameModel trans H refl).val x = (genericNameModel trans H refl).val y ↔
      nameValue F (f x) = nameValue F (f y) := by
  let W := TransitiveClosure.transClosure ({x,y} : V)
  have wt : IsTransitive W := TransitiveClosure.isTransitive_transClosure
  obtain ⟨R,d,table⟩ := equality_diagram trans H refl j filter W
  let N := genericNameModel trans H refl
  let ev (a : V) := nameValue F (f a)
  let good (a : M) := ∀ b ∈ f W, R a b ↔ nameValue F a = nameValue F b
  have defGood (A : M) : ℒₛₑₜ-predicate[M] (fun a : M => ∀ b ∈ A, R a b ↔ nameValue F a = nameValue F b) := by
    have := nameValue_definable F
    definability
  have small {a u : V} (ha : a ∈ W) (h : Child H u a) : u ∈ W := by
    obtain ⟨p,_,hit⟩ := h
    exact (OpenTuring.SetTheory.Graphs.pair_components_in wt (wt.transitive a ha _ hit)).1
  have proves {a : V} (ha : a ∈ W) (prior : ∀ u, Child H u a → good (f u)) : good (f a) := by
    intro m hm
    obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff m W).mp hm
    have old := equal_iff_match N.val (Child H) (generic_extension_extensional trans H refl)
      (quotient_members trans H refl) a b
    have new := equal_iff_match ev (Child H) (fun _ _ => mem_ext_iff.mpr) (evaluated_members H j filter) a b
    apply (table a ha b hb).trans (old.trans (Iff.trans ?_ new.symm))
    apply match_congr
    intro u hu v hv
    have inW := small hb hv
    exact (table u (small ha hu) v inW).symm.trans (prior u hu (f v) ((j.mem_iff _ _).mpr inW))
  let bad := sep (f W) (fun a => ¬good a) (defGood (f W)).not
  have none (a : M) (inside : a ∈ f W) : good a := by
    by_contra no
    obtain ⟨b,hit,least⟩ := activeChild_wellFounded (f W) F bad (fun _ h => (mem_sep_iff.mp h).1)
      ⟨a,mem_sep_iff.mpr ⟨inside,no⟩⟩
    obtain ⟨hb,miss⟩ := mem_sep_iff.mp hit
    obtain ⟨c,hc,rfl⟩ := (j.mem_image_iff b W).mp hb
    apply miss (proves hc ?_)
    intro u cu
    by_contra badU
    exact least (f u) (mem_sep_iff.mpr ⟨(j.mem_iff _ _).mpr (small hc cu),badU⟩)
      ((active_check H j filter c (f u)).mpr ⟨u,cu,rfl⟩)
  have hx : x ∈ W := TransitiveClosure.self_subset_transClosure _ (by simp)
  have hy : y ∈ W := TransitiveClosure.self_subset_transClosure _ (by simp)
  exact (table x hx y hy).symm.trans (none (f x) ((j.mem_iff _ _).mpr hx) (f y) ((j.mem_iff _ _).mpr hy))

include filter in
/-- The quotient by the projected generic embeds as an intermediate
membership model. Each member of an intermediate set is intermediate. -/
private theorem intermediate_exists : ∃ e : MembershipEndEmbedding (GenericExtension trans H refl) M,
    ∀ x : V, e.toEmbedding ((genericNameModel trans H refl).val x) = nameValue F (f x) := by
  let ev (x : V) := nameValue F (f x)
  let e := Quotient.lift ev (s := nameSetoid trans H refl) (fun x y h =>
    (intermediate_value_eq trans H refl j filter x y).mp (Quotient.sound h))
  refine ⟨⟨⟨e,?_⟩,?_⟩,fun _ => rfl⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | h a => induction b using Quotient.inductionOn with
      | h b => exact (intermediate_value_eq trans H refl j filter a b).mpr
  · intro z a
    induction a using Quotient.inductionOn with
    | h a =>
      change z ∈ ev a ↔ ∃ t ∈ (genericNameModel trans H refl).val a, z = e t
      rw [evaluated_members H j filter a z]
      constructor
      · rintro ⟨u,h,rfl⟩
        exact ⟨_,(quotient_members trans H refl a _).mpr ⟨u,h,rfl⟩,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        obtain ⟨u,h,rfl⟩ := (quotient_members trans H refl a t).mp ht
        exact ⟨u,h,rfl⟩

noncomputable def intermediateEmbedding : MembershipEndEmbedding (GenericExtension trans H refl) M :=
  Classical.choose (intermediate_exists trans H refl j filter)

theorem intermediateEmbedding_mk (x : V) :
    (intermediateEmbedding trans H refl j filter).toEmbedding ((genericNameModel trans H refl).val x) =
      nameValue F (f x) := (Classical.choose_spec (intermediate_exists trans H refl j filter)) x

end OpenTuring.SetTheory.Forcing
