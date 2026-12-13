module
public import OpenTuring.SetTheory.Forcing.Rank.Factorization

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P Q op oq π one : V}
variable (tQ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines oq a b → Refines oq b c → Refines oq a c)
variable (rQ : ∀ p ∈ Q, Refines oq p p) (H : GroundGeneric Q (Refines oq))
variable (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines oq p one)
variable (tP : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines op a b → Refines op b c → Refines op a c)
variable (fn : π ∈ Q ^ P)
variable (mono : ∀ p ∈ P, ∀ r ∈ P, Refines op r p → Refines oq (value π r) (value π p))
variable (lift : ∀ p ∈ P, ∀ q ∈ Q, Refines oq q (value π p) → ∃ r ∈ P, Refines op r p ∧ value π r = q)

include fn mono lift tP in
/-- Reverse the factor construction. A generic for the residual order
above a given initial filter yields a full ground generic whose projection
is precisely that filter. Exact lifts are available for thread restrictions. -/
theorem full_generic_of_quotient :
    letI := generic_extension_zf tQ H rQ inQ top
    ∀ J : GroundGeneric (quotientPoset tQ rQ H P π one) (Refines (check tQ H rQ one op)),
      ∃ G : GroundGeneric P (Refines op),
        (∀ p, G.holds p ↔ J.holds (check tQ H rQ one p)) ∧
          ∀ q, H.holds q ↔ q ∈ Q ∧ ∃ p, G.holds p ∧ Refines oq (value π p) q := by
  letI := generic_extension_zf tQ H rQ inQ top
  let M := GenericExtension tQ H rQ
  let j := checkEmbedding tQ H rQ inQ top
  let f := j.toEmbedding
  let S := quotientPoset tQ rQ H P π one
  intro J
  have inside (p : V) (hp : p ∈ P) := (mem_of_mem_functions fn (function_value_entry fn hp)).2
  have on (p : V) : f p ∈ S ↔ p ∈ P ∧ H.holds (value π p) := by
    rw [quotientPoset_reads]
    exact ⟨fun ⟨r,hr,h,eq⟩ => (f.injective eq).symm ▸ And.intro hr h,fun ⟨hp,h⟩ => ⟨p,hp,h,rfl⟩⟩
  let holds (p : V) := J.holds (f p)
  have cond {p : V} (hp : holds p) := (on p).mp (J.condition _ hp)
  have orderD : ℒₛₑₜ-relation[V] (Refines oq) := by unfold Refines; definability
  let G : GroundGeneric P (Refines op) := by
    refine ⟨holds,fun _ h => (cond h).1,?_,?_,?_,?_⟩
    · obtain ⟨z,hz⟩ := J.inhabited
      obtain ⟨p,_,_,rfl⟩ := (quotientPoset_reads tQ rQ H P π one z).mp (J.condition z hz)
      exact ⟨p,hz⟩
    · intro p r hp hr pr
      have selected := H.weakens (cond hp).2 (inside r hr) (mono r hr p (cond hp).1 pr)
      exact J.weakens hp ((on r).mpr ⟨hr,selected⟩) ((j.edge_iff op p r).mpr pr)
    · intro p r hp hr
      obtain ⟨z,hz,zp,zr⟩ := J.directed hp hr
      obtain ⟨a,_,_,rfl⟩ := (quotientPoset_reads tQ rQ H P π one z).mp (J.condition z hz)
      exact ⟨a,hz,(j.edge_iff op a p).mp zp,(j.edge_iff op a r).mp zr⟩
    · intro D sub dense
      have meet (z : M) (hz : z ∈ S) : ∃ r ∈ S, Refines (f op) r z ∧ r ∈ f D := by
        obtain ⟨p,hp,selected,rfl⟩ := (quotientPoset_reads tQ rQ H P π one z).mp hz
        let hits (q : V) := ∃ r ∈ D, Refines op r p ∧ value π r = q
        have d : ℒₛₑₜ-predicate[V] hits := by unfold hits Refines; definability
        obtain ⟨q,gq,r,hr,rp,rq⟩ := H.meets_below orderD rQ hits d selected (fun t ht tp => by
          obtain ⟨a,ha,ap,atT⟩ := lift p hp t ht tp
          obtain ⟨r,hr,ra⟩ := dense a ha
          have rP := sub r hr
          exact ⟨value π r,inside r rP,atT ▸ mono a ha r rP ra,r,hr,tP r rP a ha p hp ra ap,rfl⟩) tQ
        exact ⟨f r,(on r).mpr ⟨sub r hr,rq.symm ▸ gq⟩,(j.edge_iff op r p).mpr rp,(j.mem_iff r D).mpr hr⟩
      have d (B : M) : ℒₛₑₜ-predicate[M] (fun z : M => z ∈ B) := by definability
      obtain ⟨z,selected,hz⟩ := J.meets_predicate _ (d (f D)) meet
      obtain ⟨p,hp,rfl⟩ := (j.mem_image_iff z D).mp hz
      exact ⟨p,hp,selected⟩
  refine ⟨G,fun _ => Iff.rfl,fun q => ?_⟩
  constructor
  · intro hq
    let below (u : M) := ∃ x : M, (⟨u,x⟩ₖ : M) ∈ f π ∧ Refines (f oq) x (f q)
    have defined (B O a : M) : ℒₛₑₜ-predicate[M] (fun u : M => ∃ x : M, (⟨u,x⟩ₖ : M) ∈ B ∧ Refines O x a) := by
      unfold Refines
      definability
    obtain ⟨z,gz,hit⟩ := J.meets_predicate below (defined _ _ _) fun z hz => by
      obtain ⟨p,hp,gp,rfl⟩ := (quotientPoset_reads tQ rQ H P π one z).mp hz
      obtain ⟨t,gt,tp,tq⟩ := H.directed gp hq
      obtain ⟨r,hr,rp,eq⟩ := lift p hp t (H.condition _ gt) tp
      exact ⟨f r,(on r).mpr ⟨hr,eq.symm ▸ gt⟩,(j.edge_iff op r p).mpr rp,f (value π r),
        (j.edge_iff π r _).mpr (function_value_entry fn hr),(j.edge_iff oq _ q).mpr (eq.symm ▸ tq)⟩
    obtain ⟨p,hp,_,rfl⟩ := (quotientPoset_reads tQ rQ H P π one z).mp (J.condition z gz)
    obtain ⟨x,edge,le⟩ := hit
    letI := IsFunction.of_mem (j.map_function fn)
    have eq := IsFunction.unique edge ((j.edge_iff π p _).mpr (function_value_entry fn hp))
    exact ⟨H.condition _ hq,p,gz,(j.edge_iff oq _ q).mp (eq ▸ le)⟩
  · rintro ⟨hq,p,gp,pq⟩
    exact H.weakens (cond gp).2 hq pq

include tQ rQ H inQ top fn mono lift tP in
/-- Prescribe both an initial generic and a compatible ground condition
when extending a generic to the full iteration. -/
theorem full_generic_above_prefix [Countable V] (rP : ∀ p ∈ P, Refines op p p) {p : V}
    (hp : p ∈ P) (selected : H.holds (value π p)) :
    ∃ G : GroundGeneric P (Refines op), G.holds p ∧
      ∀ q, H.holds q ↔ q ∈ Q ∧ ∃ r, G.holds r ∧ Refines oq (value π r) q := by
  letI := generic_extension_zf tQ H rQ inQ top
  letI : Countable (GenericExtension tQ H rQ) := (genericNameModel tQ H rQ).onto.countable
  have laws := quotient_preorder tQ rQ H inQ top tP rP (π := π)
  have ok := (quotientPoset_reads tQ rQ H P π one _).mpr ⟨p,hp,selected,rfl⟩
  obtain ⟨J,hit⟩ := ground_generic_exists ok laws.1 laws.2
  obtain ⟨G,reads,projects⟩ := full_generic_of_quotient tQ rQ H inQ top tP fn mono lift J
  exact ⟨G,(reads p).mpr hit,projects⟩

end OpenTuring.SetTheory.Forcing
