module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.IterationClosure

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def selectedBy (Q oq π one family t b : V) : Prop :=
  ForcesBelow Q oq (value π t) (.mem 0 1 : Formula 2) ![checkName one b,family]

private theorem selected_def (Q oq π one family : V) : ℒₛₑₜ-relation[V] (selectedBy Q oq π one family) := by
  exact definable_below_pair (.mem 0 1 : Formula 2) Q oq _ _ _
    (DefinableFunction₂.comp (F := value) (DefinableFunction.const π) (DefinableFunction.projection 0))
    (DefinableFunction₁.comp (F := checkName one) (hF := checkName_definable one) (DefinableFunction.projection 1))
    (DefinableFunction.const family)

private def ActiveInFamily (P op Q oq π one A family c t : V) : Prop :=
  ∃ b ∈ ℘ (nameEntries P A), selectedBy Q oq π one family t b ∧
    ∃ u ∈ P, (⟨c,u⟩ₖ : V) ∈ b ∧ Refines op t u

private theorem active_def (P op Q oq π one A family : V) :
    ℒₛₑₜ-relation[V] (ActiveInFamily P op Q oq π one A family) := by
  have := selected_def Q oq π one family
  unfold ActiveInFamily Refines
  definability

/-- Mix a family of later-stage names selected in an initial generic
extension. Refining the weight of an entry records both the initial
decision and the weight under which the entry was originally active. -/
noncomputable def conditionalUnion (P op Q oq π one A family : V) : V :=
  boundedRelationGraph (domain (⋃ˢ domain A)) P _ (active_def P op Q oq π one A family)

theorem conditionalUnion_entry (P op Q oq π one A family z : V) :
    z ∈ conditionalUnion P op Q oq π one A family ↔
      ∃ c ∈ domain (⋃ˢ domain A), ∃ t ∈ P, z = (⟨c,t⟩ₖ : V) ∧
        ∃ b ∈ ℘ (nameEntries P A),
          ForcesBelow Q oq (value π t) (.mem 0 1 : Formula 2) ![checkName one b,family] ∧
            ∃ u ∈ P, (⟨c,u⟩ₖ : V) ∈ b ∧ Refines op t u := by
  constructor
  · intro hz
    obtain ⟨_,c,t,rfl,_⟩ := mem_boundedRelationGraph.mp hz
    obtain ⟨hc,ht,read⟩ := boundedRelationGraph_reads.mp hz
    exact ⟨c,hc,t,ht,rfl,read⟩
  · rintro ⟨c,hc,t,ht,rfl,read⟩
    exact boundedRelationGraph_reads.mpr ⟨hc,ht,read⟩

theorem conditionalUnion_allowed (P op Q oq π one A family : V) :
    conditionalUnion P op Q oq π one A family ∈ ℘ (nameEntries P A) := by
  apply mem_power_iff.mpr
  exact fun z hz => mem_union_iff.mpr (.inr (mem_boundedRelationGraph.mp hz).1)

variable {P op Q oq π one : V}
variable (tP : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines op a b → Refines op b c → Refines op a c)
variable (rP : ∀ a ∈ P, Refines op a a) (G : GroundGeneric P (Refines op))
variable (tQ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines oq a b → Refines oq b c → Refines oq a c)
variable (rQ : ∀ a ∈ Q, Refines oq a a) (H : GroundGeneric Q (Refines oq))
variable (fn : π ∈ Q ^ P)
variable (mono : ∀ p ∈ P, ∀ q ∈ P, Refines op p q → Refines oq (value π p) (value π q))
variable (projects : ∀ q, H.holds q ↔ q ∈ Q ∧ ∃ p, G.holds p ∧ Refines oq (value π p) q)

include projects fn mono in
theorem conditionalUnion_reads [Countable V] (A family : V) (z : GenericExtension tP G rP) :
    let N := genericNameModel tP G rP
    let I := genericNameModel tQ H rQ
    z ∈ N.val (conditionalUnion P op Q oq π one A family) ↔
      ∃ b ∈ ℘ (nameEntries P A), check tQ H rQ one b ∈ I.val family ∧ z ∈ N.val b := by
  let N := genericNameModel tP G rP
  let I := genericNameModel tQ H rQ
  let mix := conditionalUnion P op Q oq π one A family
  have inside (p : V) (hp : p ∈ P) := (mem_of_mem_functions fn (function_value_entry fn hp)).2
  have reads (b : V) : check tQ H rQ one b ∈ I.val family ↔
      ∃ q, H.holds q ∧ ForcesBelow Q oq q (.mem 0 1 : Formula 2) ![checkName one b,family] :=
    generic_below_truth tQ rQ H (.mem 0 1 : Formula 2) ![checkName one b,family]
  change z ∈ N.val mix ↔ _
  rw [N.members]
  constructor
  · rintro ⟨c,t,entry,gt,rfl⟩
    obtain ⟨_,_,b,hb,sel,u,hu,hit,tu⟩ := boundedRelationGraph_reads.mp entry
    have tq := inside t (G.condition t gt)
    have active := (projects _).mpr ⟨tq,t,gt,rQ _ tq⟩
    exact ⟨b,hb,(reads b).mpr ⟨_,active,sel⟩,(N.members _ b).mpr ⟨c,u,hit,G.weakens gt hu tu,rfl⟩⟩
  · rintro ⟨b,hb,select,zIn⟩
    obtain ⟨q,hq,force⟩ := (reads b).mp select
    obtain ⟨_,s,gs,sq⟩ := (projects q).mp hq
    obtain ⟨c,u,entry,gu,rfl⟩ := (N.members _ b).mp zIn
    obtain ⟨t,gt,ts,tu⟩ := G.directed gs gu
    have tt := G.condition _ gt
    have tq := tQ _ (inside _ tt) _ (inside _ (G.condition _ gs)) q (H.condition _ hq)
      (mono t tt s (G.condition _ gs) ts) sq
    have decide : selectedBy Q oq π one family t b := fun r hr rt =>
      force r hr (tQ r hr _ (inside _ tt) q (H.condition _ hq) rt tq)
    have pool : c ∈ domain (⋃ˢ domain A) := by
      rcases mem_union_iff.mp (mem_power_iff.mp hb _ entry) with raw | box
      · exact mem_domain_of_kpair_mem raw
      · obtain ⟨x,hx,y,_,eq⟩ := mem_prod_iff.mp box
        exact (kpair_inj eq).1.symm ▸ hx
    exact ⟨c,t,boundedRelationGraph_reads.mpr ⟨pool,tt,b,hb,decide,u,G.condition _ gu,entry,tu⟩,gt,rfl⟩

include projects fn mono in
/-- A mixed name evaluates to a legal collapse condition when the
selected graphs form a short, compatible family in the extension. -/
theorem conditionalUnion_levy [Countable V] {p₁ : V} (inside : p₁ ∈ P)
    (top : ∀ p ∈ P, Refines op p p₁) (A family : V) :
    letI := generic_extension_zf tP G rP inside top
    let N := genericNameModel tP G rP
    let I := genericNameModel tQ H rQ
    let selected := fun b : V => check tQ H rQ one b ∈ I.val family
    ∀ (γ α : Ordinal (GenericExtension tP G rP)) (X s : GenericExtension tP G rP),
      Iteration.AdmitsUnions γ α → s ∈ levy γ.val X ^ α.val →
      (∀ x, x ∈ range s ↔ ∃ b ∈ ℘ (nameEntries P A), selected b ∧ x = N.val b) →
      (∀ i ∈ α.val, ∀ j ∈ α.val, ∀ u v w : GenericExtension tP G rP,
        (⟨u,v⟩ₖ : GenericExtension tP G rP) ∈ value s i →
        (⟨u,w⟩ₖ : GenericExtension tP G rP) ∈ value s j → v = w) →
      N.val (conditionalUnion P op Q oq π one A family) ∈ levy γ.val X ∧
        ∀ b ∈ ℘ (nameEntries P A), selected b → N.val b ⊆ N.val (conditionalUnion P op Q oq π one A family) := by
  dsimp only
  letI := generic_extension_zf tP G rP inside top
  let N := genericNameModel tP G rP
  intro γ α X s room sf indexed compatible
  have same : N.val (conditionalUnion P op Q oq π one A family) = ⋃ˢ range s := by
    apply mem_ext_iff.mpr
    intro z
    rw [mem_sUnion_iff]
    apply (conditionalUnion_reads (one := one) tP rP G tQ rQ H fn mono projects A family z).trans
    constructor
    · rintro ⟨b,hb,selected,hz⟩
      exact ⟨_,(indexed _).mpr ⟨b,hb,selected,rfl⟩,hz⟩
    · rintro ⟨x,hx,hz⟩
      obtain ⟨b,hb,selected,rfl⟩ := (indexed x).mp hx
      exact ⟨b,hb,selected,hz⟩
  rw [same]
  exact ⟨levy_union_compatible γ α room.1 room.2.1 room.2.2.1 room.2.2.2 sf compatible,
    fun b hb selected z hz => mem_sUnion_iff.mpr ⟨_,(indexed _).mpr ⟨b,hb,selected,rfl⟩,hz⟩⟩

end OpenTuring.SetTheory.Forcing
