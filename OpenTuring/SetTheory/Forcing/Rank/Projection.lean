module
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Choice.CoveredSuccessors
public import OpenTuring.SetTheory.Forcing.CarrierEnumeration

public section

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P Q orderP orderQ π : V}

/-- Restrict a full generic filter to an initial forcing. A lift of a
stronger initial condition may further strengthen it, as happens with
dense presentations of an iteration. -/
theorem GroundGeneric.project (G : GroundGeneric P (Refines orderP))
    (projection : π ∈ Q ^ P)
    (refl : ∀ q ∈ Q, Refines orderQ q q)
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines orderQ a b → Refines orderQ b c → Refines orderQ a c)
    (mono : ∀ p ∈ P, ∀ r ∈ P, Refines orderP r p → Refines orderQ (value π r) (value π p))
    (lift : ∀ p ∈ P, ∀ q ∈ Q, Refines orderQ q (value π p) →
      ∃ r ∈ P, Refines orderP r p ∧ Refines orderQ (value π r) q) :
    ∃ H : GroundGeneric Q (Refines orderQ), ∀ q,
      H.holds q ↔ q ∈ Q ∧ ∃ p, G.holds p ∧ Refines orderQ (value π p) q := by
  let holds (q : V) := q ∈ Q ∧ ∃ p, G.holds p ∧ Refines orderQ (value π p) q
  have inside {p : V} (hp : p ∈ P) := (mem_of_mem_functions projection (function_value_entry projection hp)).2
  have here {p : V} (hp : G.holds p) : holds (value π p) :=
    ⟨inside (G.condition _ hp),p,hp,refl _ (inside (G.condition _ hp))⟩
  refine ⟨⟨holds,fun _ h => h.1,?_,?_,?_,?_⟩,fun _ => Iff.rfl⟩
  · obtain ⟨p,hp⟩ := G.inhabited
    exact ⟨_,here hp⟩
  · rintro a b ⟨ha,p,hp,pa⟩ hb ab
    exact ⟨hb,p,hp,trans _ (inside (G.condition _ hp)) _ ha _ hb pa ab⟩
  · rintro a b ⟨ha,p,hp,pa⟩ ⟨hb,q,hq,qb⟩
    obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
    have below {s y : V} (hs : G.holds s) (hy : y ∈ Q)
        (rs : Refines orderP r s) (sy : Refines orderQ (value π s) y) :=
      trans _ (inside (G.condition _ hr)) _ (inside (G.condition _ hs)) _ hy
        (mono _ (G.condition _ hs) _ (G.condition _ hr) rs) sy
    exact ⟨_,here hr,below hp ha rp pa,below hq hb rq qb⟩
  · intro d sub dense
    let meets (r : V) := ∃ q ∈ d, Refines orderQ (value π r) q
    have defined : ℒₛₑₜ-predicate[V] meets := by unfold meets Refines; definability
    obtain ⟨r,hr,q,hq,rq⟩ := G.meets_predicate meets defined fun p hp => by
      obtain ⟨q,hq,qp⟩ := dense _ (inside hp)
      obtain ⟨r,hr,rp,rq⟩ := lift p hp q (sub q hq) qp
      exact ⟨r,hr,rp,q,hq,rq⟩
    exact ⟨q,hq,sub q hq,r,hr,rq⟩

/-- The projected filter is a set of the full extension. Its members are
exactly the checks of the initial conditions it contains. -/
theorem projected_filter_set {one : V}
    (trans : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines orderP a b → Refines orderP b c → Refines orderP a c)
    (G : GroundGeneric P (Refines orderP)) (refl : ∀ p ∈ P, Refines orderP p p)
    (topIn : one ∈ P) (top : ∀ p ∈ P, Refines orderP p one)
    (projection : π ∈ Q ^ P) (H : GroundGeneric Q (Refines orderQ))
    (reads : ∀ q, H.holds q ↔ q ∈ Q ∧ ∃ p, G.holds p ∧ Refines orderQ (value π p) q) :
    ∃ h : GenericExtension trans G refl, ∀ z, z ∈ h ↔ ∃ q, H.holds q ∧ z = check trans G refl one q := by
  let M := GenericExtension trans G refl
  letI := generic_extension_zf trans G refl topIn top
  let j := checkEmbedding trans G refl topIn top
  let f := j.toEmbedding
  obtain ⟨F,Fset⟩ := generic_filter_set trans G refl one
  let meets (x : M) := ∃ p ∈ F, ∃ q : M, (⟨p,q⟩ₖ : M) ∈ f π ∧ Refines (f orderQ) q x
  have defined (A D R : M) : ℒₛₑₜ-predicate[M] (fun x : M => ∃ p ∈ A, ∃ q : M, (⟨p,q⟩ₖ : M) ∈ D ∧ (⟨q,x⟩ₖ : M) ∈ R) := by definability
  have d : ℒₛₑₜ-predicate[M] meets := defined F (f π) (f orderQ)
  refine ⟨sep (f Q) meets d,fun z => mem_sep_iff.trans ?_⟩
  constructor
  · rintro ⟨hq,p,hp,y,edge,below⟩
    obtain ⟨q,qQ,rfl⟩ := (j.mem_image_iff z Q).mp hq
    obtain ⟨r,hr,rfl⟩ := (Fset p).mp hp
    have old := function_value_entry projection (G.condition _ hr)
    have mapped := (j.edge_iff π r (value π r)).mpr old
    obtain ⟨_,_,only⟩ := exists_unique_of_mem_function (j.map_function projection) (f r)
      ((j.mem_iff _ _).mpr (G.condition _ hr))
    have same : y = f (value π r) := (only y edge).trans (only _ mapped).symm
    exact ⟨q,(reads q).mpr ⟨qQ,r,hr,(j.edge_iff orderQ _ _).mp (same ▸ below)⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨qQ,r,hr,below⟩ := (reads q).mp hq
    exact ⟨(j.mem_iff q Q).mpr qQ,f r,(Fset _).mpr ⟨r,hr,rfl⟩,f (value π r),
      (j.edge_iff π _ _).mpr (function_value_entry projection (G.condition _ hr)),
      (j.edge_iff orderQ _ _).mpr below⟩

end OpenTuring.SetTheory.Forcing
