module
public import OpenTuring.SetTheory.Forcing.Extension

public section
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
/-- A stronger condition extends a condition that already pairs this element
with the name. -/
@[expose] def Supports (Q r x p : V) : Prop :=
  ∃ q ∈ Q, q ⊆ p ∧ (⟨x,q⟩ₖ : V) ∈ r

/-- Each ground relation has densely many conditions deciding all of its entries on W. -/
@[expose] def DenseSubsetDecisions (Q W : V) : Prop :=
  ∀ r : V, ∃ B ⊆ Q, (∀ p ∈ Q, ∃ q ∈ B, p ⊆ q) ∧
      ∀ q ∈ B, ∀ x ∈ W, Supports Q r x q ∨ ∀ t ∈ Q, q ⊆ t → ¬Supports Q r x t

theorem supports_definable_at (Q r p : V) : ℒₛₑₜ-predicate[V] (fun x => Supports Q r x p) := by
  unfold Supports
  definability

variable {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

theorem check_membership_test (Q order one name : V) :
    ℒₛₑₜ-relation[V] (fun x p => ForcesMember Q order p (checkName one x) name) := by
  have d := checkName_definable one
  exact Definable.substitution forcesMember_defines.to_definable
    (f := ![fun _ => Q,fun _ => order,fun e : Fin 2 → V => e 1,fun e => checkName one (e 0),fun _ => name]) (by
      intro i
      have cases : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
      rcases cases i with rfl | rfl | rfl | rfl | rfl <;>
        first | exact DefinableFunction.const _ | exact DefinableFunction.projection _ | exact DefinableFunction₁.comp (F := checkName one) (DefinableFunction.projection 0))

/-- The positive conditions for “check x belongs to A” form a ground
relation on W × Q for every name A. Its generic reading is exact, even
when the ground model has externally nonstandard membership. -/
theorem ground_subset_presentation (W : V)
    (orderReads : ∀ p ∈ Q, ∀ q ∈ Q, Refines order p q ↔ q ⊆ p)
    (A : GenericExtension trans G refl) :
    ∃ r ⊆ W ×ˢ Q, ∀ x ∈ W, check trans G refl one x ∈ A ↔ ∃ p, G.holds p ∧ Supports Q r x p := by
  obtain ⟨a,rfl⟩ := (Quotient.mk_surjective : Function.Surjective (Quotient.mk (nameSetoid trans G refl))) A
  let test (x p : V) := ForcesMember Q order p (checkName one x) a
  let r := boundedRelationGraph W Q test (check_membership_test Q order one a)
  have edge (x p : V) : (⟨x,p⟩ₖ : V) ∈ r ↔ x ∈ W ∧ p ∈ Q ∧ test x p := boundedRelationGraph_reads
  have supports {x p : V} (hx : x ∈ W) (hp : p ∈ Q) : Supports Q r x p ↔ test x p := by
    constructor
    · rintro ⟨q,hq,le,hit⟩
      exact force_member_mono trans hp ((orderReads p hp q hq).mpr le) ((edge x q).mp hit).2.2
    · intro hit
      exact ⟨p,hp,subset_refl _,(edge x p).mpr ⟨hx,hp,hit⟩⟩
  refine ⟨r,fun z hz => (mem_boundedRelationGraph.mp hz).1,fun x hx => ?_⟩
  change quotientMembership trans G refl (Quotient.mk _ (checkName one x)) (Quotient.mk _ a) ↔ _
  rw [quotientMembership_mk]
  exact exists_congr fun p => and_congr_right fun hp => (supports hx (G.condition p hp)).symm

include topIn top in
/-- Every subset of a checked ground set really is old if the forcing
order is extension and simultaneous deciders are dense. The subset name
is obtained by ground Separation using the actual atomic forcing formula. -/
theorem no_new_subsets_of_dense_deciders {W : V}
    (orderReads : ∀ p ∈ Q, ∀ q ∈ Q, Refines order p q ↔ q ⊆ p)
    (deciders : DenseSubsetDecisions Q W)
    (A : GenericExtension trans G refl) (sub : A ⊆ check trans G refl one W) :
    ∃ Y ⊆ W, A = check trans G refl one Y := by
  obtain ⟨r,_,reads⟩ := ground_subset_presentation (one := one) trans G refl W orderReads A
  obtain ⟨B,bound,dense,law⟩ := deciders r
  obtain ⟨p,hp,gp⟩ := G.meets B bound fun t ht => by
    obtain ⟨q,hq,tq⟩ := dense t ht
    exact ⟨q,hq,(orderReads q (bound _ hq) t ht).mpr tq⟩
  let Y := sep W (fun x => Supports Q r x p) (supports_definable_at Q r p)
  have yLaw (x : V) : x ∈ Y ↔ x ∈ W ∧ Supports Q r x p := mem_sep_iff
  have seen {x : V} (hx : x ∈ W) : check trans G refl one x ∈ A ↔ Supports Q r x p := by
    rw [reads x hx]
    constructor
    · rintro ⟨q,gq,u,hu,uq,entry⟩
      obtain ⟨t,gt,tp,tq⟩ := G.directed gp gq
      have ht := G.condition t gt
      have positive : Supports Q r x t := ⟨u,hu,subset_trans uq ((orderReads t ht q (G.condition q gq)).mp tq),entry⟩
      exact (law p hp x hx).resolve_right (fun no => no t ht ((orderReads t ht p (bound p hp)).mp tp) positive)
    · exact fun yes => ⟨p,gp,yes⟩
  refine ⟨Y,fun x hx => ((yLaw x).mp hx).1,generic_extension_extensional trans G refl _ _ (fun z => ?_)⟩
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := (mem_check_iff trans G refl topIn top z W).mp (sub z hz)
    exact (mem_check_iff trans G refl topIn top _ Y).mpr ⟨x,(yLaw x).mpr ⟨hx,(seen hx).mp hz⟩,rfl⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩ := (mem_check_iff trans G refl topIn top z Y).mp hz
    obtain ⟨hw,yes⟩ := (yLaw x).mp hx
    exact (seen hw).mpr yes

end OpenTuring.SetTheory.Forcing
