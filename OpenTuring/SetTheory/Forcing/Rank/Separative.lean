module
public import OpenTuring.SetTheory.Forcing.Rank.FactorGeneric
public import OpenTuring.SetTheory.Forcing.Rank.OrderIso

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Separative modification of an internal forcing order: p is below q
when every extension of p is compatible with q. Keeping the same
underlying sets makes the original ground names available in its quotient. -/
noncomputable def separativeOrder (P o : V) : V :=
  boundedRelationGraph P P (fun p q : V => ∀ r ∈ P, Refines o r p → ∃ s ∈ P, Refines o s r ∧ Refines o s q)
    (by unfold Refines; definability)

theorem separative_reads {P o p q : V} (hp : p ∈ P) (hq : q ∈ P) :
    Refines (separativeOrder P o) p q ↔ ∀ r ∈ P, Refines o r p → ∃ s ∈ P, Refines o s r ∧ Refines o s q := by
  change (⟨p,q⟩ₖ : V) ∈ boundedRelationGraph _ _ _ _ ↔ _
  rw [boundedRelationGraph_reads]
  simp only [hp,hq,true_and]

variable {P o one : V} (tr : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines o a b → Refines o b c → Refines o a c)
variable (rf : ∀ p ∈ P, Refines o p p) (topIn : one ∈ P) (top : ∀ p ∈ P, Refines o p one)

include tr rf in
theorem separative_mono {p q : V} (hp : p ∈ P) (hq : q ∈ P) (pq : Refines o p q) :
    Refines (separativeOrder P o) p q :=
  (separative_reads hp hq).mpr fun r hr rp => ⟨r,hr,rf r hr,tr r hr p hp q hq rp pq⟩

include tr rf in
theorem separative_refl : ∀ p ∈ P, Refines (separativeOrder P o) p p :=
  fun p hp => separative_mono tr rf hp hp (rf p hp)

include tr in
theorem separative_trans : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines (separativeOrder P o) a b →
    Refines (separativeOrder P o) b c → Refines (separativeOrder P o) a c := by
  intro a ha b hb c hc ab bc
  apply (separative_reads ha hc).mpr
  intro r hr ra
  obtain ⟨s,hs,sr,sb⟩ := (separative_reads ha hb).mp ab r hr ra
  obtain ⟨t,ht,ts,tc⟩ := (separative_reads hb hc).mp bc s hs sb
  exact ⟨t,ht,tr t ht s hs r hr ts sr,tc⟩

variable (G : GroundGeneric P (Refines o))

include tr rf in
theorem GroundGeneric.separative_weakening {p q : V} (hp : G.holds p) (hq : q ∈ P)
    (pq : Refines (separativeOrder P o) p q) : G.holds q := by
  have ordDef : ℒₛₑₜ-relation[V] (Refines o) := by unfold Refines; definability
  have belowDef : ℒₛₑₜ-predicate[V] (fun t => Refines o t q) := by unfold Refines; definability
  obtain ⟨s,hs,sq⟩ := G.meets_below ordDef rf _ belowDef hp ((separative_reads (G.condition _ hp) hq).mp pq) tr
  exact G.weakens hs hq sq

include tr rf in
theorem separative_generic : ∃ H : GroundGeneric P (Refines (separativeOrder P o)), ∀ p, H.holds p ↔ G.holds p := by
  refine ⟨⟨G.holds,G.condition,G.inhabited,fun hp hq pq => G.separative_weakening tr rf hp hq pq,?_,?_⟩,fun _ => Iff.rfl⟩
  · intro p q hp hq
    obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
    exact ⟨r,hr,separative_mono tr rf (G.condition _ hr) (G.condition _ hp) rp,
      separative_mono tr rf (G.condition _ hr) (G.condition _ hq) rq⟩
  · intro d sub dense
    let above (r : V) := ∃ p ∈ d, Refines o r p
    have defined : ℒₛₑₜ-predicate[V] above := by unfold above Refines; definability
    obtain ⟨r,gr,p,hp,rp⟩ := G.meets_predicate above defined fun s hs => by
      obtain ⟨p,hp,ps⟩ := dense s hs
      obtain ⟨r,hr,rp,rs⟩ := (separative_reads (sub p hp) hs).mp ps p (sub p hp) (rf p (sub p hp))
      exact ⟨r,hr,rs,p,hp,rp⟩
    exact ⟨p,hp,G.weakens gr (sub p hp) rp⟩

include tr rf in
theorem separative_iff_all_generics [Countable V] {p q : V} (hp : p ∈ P) (hq : q ∈ P) :
    Refines (separativeOrder P o) p q ↔ ∀ G : GroundGeneric P (Refines o), G.holds p → G.holds q := by
  refine ⟨fun pq G h => G.separative_weakening tr rf h hq pq,fun all => (separative_reads hp hq).mpr ?_⟩
  intro r hr rp
  obtain ⟨G,gr⟩ := ground_generic_exists hr rf tr
  obtain ⟨s,gs,sr,sq⟩ := G.directed gr (all G (G.weakens gr hp rp))
  exact ⟨s,G.condition _ gs,sr,sq⟩

include topIn top in
/-- Replacing the order by its separative modification preserves the
entire name model and all ground checks. -/
theorem separative_model :
    ∃ H : GroundGeneric P (Refines (separativeOrder P o)), ∃ e : GenericExtension tr G rf ≃
      GenericExtension (separative_trans tr) H (separative_refl tr rf),
      (∀ a b, a ∈ b ↔ e a ∈ e b) ∧ ∀ x : V, e (check tr G rf one x) = check (separative_trans tr) H (separative_refl tr rf) one x := by
  obtain ⟨H,same⟩ := separative_generic tr rf G
  have idAt {p : V} (hp : p ∈ P) : value (identity P) p = p := value_of_entry (kpair_mem_identity_iff.mpr ⟨hp,rfl⟩)
  have recover (p : V) (hp : p ∈ P) : G.holds p ↔ H.holds (value (identity P) p) := by rw [idAt hp,same]
  have projects (q : V) : H.holds q ↔ q ∈ P ∧ ∃ p, G.holds p ∧ Refines (separativeOrder P o) (value (identity P) p) q := by
    constructor
    · intro hq
      have ok := H.condition _ hq
      exact ⟨ok,q,(same q).mp hq,by rw [idAt ok]; exact separative_refl tr rf q ok⟩
    · rintro ⟨hq,p,hp,pq⟩
      exact H.weakens ((recover p (G.condition _ hp)).mp hp) hq pq
  exact ⟨H,recoverable_projection_equiv G H (identity_mem_function P) tr rf topIn top
    (separative_trans tr) (separative_refl tr rf) topIn (fun p hp => separative_mono tr rf hp topIn (top p hp)) projects recover⟩

section Projection
variable {Q oq π q₁ : V}
variable (tQ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines oq a b → Refines oq b c → Refines oq a c)
variable (rQ : ∀ a ∈ Q, Refines oq a a) (H : GroundGeneric Q (Refines oq))
variable (inQ : q₁ ∈ Q) (topQ : ∀ a ∈ Q, Refines oq a q₁)
variable (fn : π ∈ Q ^ P)
variable (mono : ∀ p ∈ P, ∀ r ∈ P, Refines o r p → Refines oq (value π r) (value π p))
variable (lift : ∀ p ∈ P, ∀ q ∈ Q, Refines oq q (value π p) → ∃ r ∈ P, Refines o r p ∧ value π r = q)

include tr rf fn mono lift in
/-- Over a fixed initial generic, test residual strengthening by all full
generics with that projection. The quotient may have new dense sets. -/
theorem quotient_separative_iff [Countable V] {p q : V} (hp : p ∈ P) (hq : q ∈ P)
    (gp : H.holds (value π p)) (gq : H.holds (value π q)) :
    letI := generic_extension_zf tQ H rQ inQ topQ
    let S := quotientPoset tQ rQ H P π q₁
    let f := check tQ H rQ q₁
    Refines (separativeOrder S (f o)) (f p) (f q) ↔ ∀ G : GroundGeneric P (Refines o),
      (∀ a, H.holds a ↔ a ∈ Q ∧ ∃ r, G.holds r ∧ Refines oq (value π r) a) → G.holds p → G.holds q := by
  letI := generic_extension_zf tQ H rQ inQ topQ
  letI : Countable (GenericExtension tQ H rQ) := (genericNameModel tQ H rQ).onto.countable
  let f := checkEmbedding tQ H rQ inQ topQ
  have law := quotient_preorder tQ rQ H inQ topQ tr rf (π := π)
  have memP := (quotientPoset_reads tQ rQ H P π q₁ _).mpr ⟨p,hp,gp,rfl⟩
  have memQ := (quotientPoset_reads tQ rQ H P π q₁ _).mpr ⟨q,hq,gq,rfl⟩
  apply (separative_iff_all_generics law.2 law.1 memP memQ).trans

  constructor
  · intro holds G proj selected
    have weak (r : V) (hr : r ∈ P) (a : V) (ha : a ∈ Q) (le : Refines oq a (value π r)) :
        ∃ s ∈ P, Refines o s r ∧ Refines oq (value π s) a := by
      obtain ⟨s,hs,sr,eq⟩ := lift r hr a ha le
      exact Exists.intro s ⟨hs,sr,eq.symm ▸ rQ a ha⟩
    obtain ⟨J,reads⟩ := quotient_generic tQ rQ H inQ topQ tr rf G fn mono weak proj
    obtain ⟨a,ha,eq⟩ := (reads _).mp (holds J ((reads _).mpr ⟨p,selected,rfl⟩))
    exact (f.toEmbedding.injective eq).symm ▸ ha
  · intro holds J selected
    obtain ⟨G,reads,proj⟩ := full_generic_of_quotient tQ rQ H inQ topQ tr fn mono lift J
    exact (reads q).mp (holds G proj ((reads p).mpr selected))

end Projection
end OpenTuring.SetTheory.Forcing
