module
public import OpenTuring.SetTheory.Forcing.Rank.Limit

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def splice (p q a : V) := q ∪ (p \ (p ↾ a))

theorem splice_edge (p q a i x : V) : (⟨i,x⟩ₖ : V) ∈ splice p q a ↔
    (⟨i,x⟩ₖ : V) ∈ q ∨ (⟨i,x⟩ₖ : V) ∈ p ∧ i ∉ a := by
  classical
  simp only [splice,mem_union_iff,mem_sdiff_iff,kpair_mem_restrict_iff]
  tauto

theorem splice_function {p q a b X Y : V} (pf : p ∈ X ^ b) (qf : q ∈ Y ^ a) (sub : a ⊆ b) :
    splice p q a ∈ (X ∪ Y) ^ b := by
  classical
  apply mem_function.intro
  · intro t ht
    rcases mem_union_iff.mp ht with before | after
    · obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function qf t before)
      exact mem_prod_iff.mpr ⟨i,sub i hi,x,mem_union_iff.mpr (.inr hx),rfl⟩
    · obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function pf t (mem_sdiff_iff.mp after).1)
      exact mem_prod_iff.mpr ⟨i,hi,x,mem_union_iff.mpr (.inl hx),rfl⟩
  · intro i hi
    by_cases early : i ∈ a
    · obtain ⟨x,hx,unique⟩ := exists_unique_of_mem_function qf i early
      exact ⟨x,(splice_edge _ _ _ _ _).mpr (.inl hx),fun y hy => unique y
        (((splice_edge _ _ _ _ _).mp hy).resolve_right (fun h => h.2 early))⟩
    · obtain ⟨x,hx,unique⟩ := exists_unique_of_mem_function pf i hi
      refine ⟨x,(splice_edge _ _ _ _ _).mpr (.inr ⟨hx,early⟩),fun y hy => unique y ?_⟩
      exact (((splice_edge _ _ _ _ _).mp hy).resolve_left (fun h => early (mem_of_mem_functions qf h).1)).1

theorem splice_restrict {p q a i : V} (sub : i ⊆ a) :
    (splice p q a) ↾ i = q ↾ i := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_restrict_iff,mem_restrict_iff]
  constructor
  · rintro ⟨hit,k,hk,x,rfl⟩
    exact ⟨((splice_edge _ _ _ _ _).mp hit).resolve_right (fun h => h.2 (sub k hk)),k,hk,x,rfl⟩
  · rintro ⟨hit,k,hk,x,rfl⟩
    exact ⟨(splice_edge _ _ _ _ _).mpr (.inl hit),k,hk,x,rfl⟩

private theorem splice_support {p q cuts : V} {a b : Ordinal V} (le : a ≤ b) {X Y : V}
    (pf : p ∈ X ^ b.val) (qf : q ∈ Y ^ a.val) (ps : Support cuts b.val p) (qs : Support cuts a.val q) :
    Support cuts b.val (splice p q a.val) := by
  let g := splice p q a.val
  letI := IsFunction.of_mem (splice_function pf qf le)
  intro d hd ord db
  by_cases small : d ⊆ a.val
  · obtain ⟨k,hk,bound⟩ := qs d hd ord small
    exact ⟨k,hk,fun i hi after =>
      (value_of_entry ((splice_edge p q a.val i _).mpr (.inl (function_value_entry qf (small i hi))))).trans (bound i hi after)⟩
  · obtain ⟨k,hk,bound⟩ := ps d hd ord db
    have ad := lt_of_not_ge (show ¬ord.toOrdinal ≤ a from small)
    let k' := max (ord.of_mem hk).toOrdinal a
    have early : k' < ord.toOrdinal := max_lt (show (ord.of_mem hk).toOrdinal < ord.toOrdinal from hk) ad
    refine ⟨k'.val,early,fun i hi after => ?_⟩
    have late : i ∉ a.val := fun h => after ((le_max_right _ a : a ≤ k') i h)
    have past : i ∉ k := fun h => after ((le_max_left (ord.of_mem hk).toOrdinal a : _ ≤ k') i h)
    exact (value_of_entry ((splice_edge p q a.val i _).mpr (.inr ⟨function_value_entry pf (db i hi),late⟩))).trans (bound i hi past)

/-- Replacing an initial segment keeps the later names. This is the
lifting property of an iteration successor, in coordinates. -/
def PrefixStable (previous ord step next : V) : Prop :=
  ∀ p q x : V, (⟨p,x⟩ₖ : V) ∈ step → q ∈ previous → Refines ord q p →
    (⟨q,x⟩ₖ : V) ∈ step ∧ Refines next (⟨q,x⟩ₖ : V) (⟨p,x⟩ₖ : V)

theorem successor_stable [Countable V] {Q o A one : V}
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
    (refl : ∀ p ∈ Q, Refines o p p) (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines o p one) :
    PrefixStable Q o (successorPoset Q o A) (successorOrder Q o A) := by
  intro p q x old hq qp
  obtain ⟨hp,inPool,force⟩ := (successorPoset_reads Q o A p x).mp old
  have mem := (successorPoset_reads Q o A q x).mpr ⟨hq,inPool,fun s hs sq =>
    force s hs (trans s hs q hq p hp sq qp)⟩
  refine ⟨mem,(successorOrder_reads trans refl topIn top mem old).mpr ?_⟩
  simp only [kpair.π₁_kpair,kpair.π₂_kpair]
  exact ⟨qp,fun _ _ => subset_refl _⟩

/-- A strengthening of a prefix lifts by leaving the tail names in
place. Internal transfinite induction certifies every intervening
successor condition, including in an externally ill-founded ground. -/
theorem lift_restriction {steps orders cuts p q : V} {a b : Ordinal V} (le : a ≤ b)
    (hp : Thread steps cuts b.val p) (hq : Thread steps cuts a.val q)
    (below : Refines (limitOrder steps orders cuts a.val) q (p ↾ a.val))
    (stable : ∀ i ∈ b.val, PrefixStable (limitPoset steps cuts i) (limitOrder steps orders cuts i)
      (value steps i) (value orders i)) :
    ∃ g, Thread steps cuts b.val g ∧ Refines (limitOrder steps orders cuts b.val) g p ∧ g ↾ a.val = q := by
  let g := splice p q a.val
  have fn := splice_function hp.function hq.function le
  letI := IsFunction.of_mem fn
  have supports := splice_support le hp.function hq.function hp.support hq.support
  let good (i : V) := i ∈ b.val → coordinate g i ∈ value steps i ∧
    Refines (value orders i) (coordinate g i) (coordinate p i)
  have defined : ℒₛₑₜ-predicate[V] good := by unfold good coordinate Refines; definability
  have all : ∀ i : Ordinal V, good i.val := by
    apply transfinite_induction good defined
    intro i ih ib
    by_cases early : i.val ∈ a.val
    · have ci : coordinate g i.val = coordinate q i.val := by
        have same : g ↾ i.val = q ↾ i.val := splice_restrict (a.ordinal.toIsTransitive.transitive _ early)
        have v : value g i.val = value q i.val := value_of_entry ((splice_edge _ _ _ _ _).mpr (.inl (function_value_entry hq.function early)))
        simp only [coordinate,same,v]
      have old := (limitOrder_reads hq (hp.restrict le a.ordinal)).mp below i.val early
      rw [coordinate_restrict hp.function le a.ordinal early] at old
      exact ci.symm ▸ And.intro (hq.legal _ early) old
    · have low : i ≤ b := le_of_lt ib
      have typed := ClosedChoice.restriction_fn fn low
      have old := hp.restrict low i.ordinal
      have smaller (k : V) (hk : k ∈ i.val) := ih (i.ordinal.of_mem hk).toOrdinal hk (low k hk)
      have fresh : Thread steps cuts i.val (g ↾ i.val) :=
        ⟨IsFunction.of_mem typed,domain_eq_of_mem_function typed,fun k hk =>
          (coordinate_restrict fn low i.ordinal hk).symm ▸ (smaller k hk).1,
          supports.restrict fn low⟩
      have better : Refines (limitOrder steps orders cuts i.val) (g ↾ i.val) (p ↾ i.val) := by
        apply (limitOrder_reads fresh old).mpr
        intro k hk
        rw [coordinate_restrict fn low i.ordinal hk,coordinate_restrict hp.function low i.ordinal hk]
        exact (smaller k hk).2
      have v : value g i.val = value p i.val := value_of_entry ((splice_edge _ _ _ _ _).mpr (.inr ⟨function_value_entry hp.function ib,early⟩))
      change (⟨g ↾ i.val,value g i.val⟩ₖ : V) ∈ _ ∧ Refines _ (⟨g ↾ i.val,value g i.val⟩ₖ : V) _
      rw [v]
      exact stable i.val ib _ _ _ (hp.legal _ ib) (mem_limit.mpr fresh) better
  have each (i : V) (hi : i ∈ b.val) := all (b.ordinal.of_mem hi).toOrdinal hi
  have final : Thread steps cuts b.val g := ⟨IsFunction.of_mem fn,domain_eq_of_mem_function fn,
    fun i hi => (each i hi).1,supports⟩
  letI := hq.fn
  exact ⟨g,final,(limitOrder_reads final hp).mpr fun i hi => (each i hi).2,
    (splice_restrict (p := p) (q := q) (subset_refl a.val)).trans (IsFunction.restrict_eq_self q a.val (hq.length ▸ subset_refl _))⟩

end OpenTuring.SetTheory.Forcing.Iteration
