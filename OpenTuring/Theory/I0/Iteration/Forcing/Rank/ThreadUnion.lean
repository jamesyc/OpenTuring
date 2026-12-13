module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterCoordinates

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- At an inverse limit, coherent partial threads covering the height
have an actual union condition. Every earlier direct-limit support
bound is inherited from a thread reaching the corresponding cut. -/
theorem inverse_union {steps cuts pieces : V} (height : Ordinal V) (inverse : height.val ∉ cuts)
    (threads : ∀ p ∈ pieces, ∃ a : Ordinal V, a ≤ height ∧ Thread steps cuts a.val p)
    (directed : ∀ p ∈ pieces, ∀ q ∈ pieces, ∃ r ∈ pieces, p ⊆ r ∧ q ⊆ r)
    (covers : ∀ i ∈ height.val, ∃ p ∈ pieces, i ∈ domain p) :
    let g := ⋃ˢ pieces
    g ∈ limitPoset steps cuts height.val ∧ ∀ p ∈ pieces, g ↾ (domain p) = p := by
  let g := ⋃ˢ pieces
  have parts (p : V) (hp : p ∈ pieces) : domain p ⊆ height.val ∧ p ∈ range g ^ domain p := by
    obtain ⟨a,le,t⟩ := threads p hp
    letI := t.fn
    have incl : range p ⊆ range g := by
      intro y hy
      obtain ⟨x,hit⟩ := mem_range_iff.mp hy
      exact mem_range_of_kpair_mem (mem_sUnion_iff.mpr ⟨p,hp,hit⟩)
    exact ⟨t.length.symm ▸ le,mem_function_of_mem_function_of_subset (IsFunction.mem_function p) incl⟩
  have gf := directed_union_function parts directed covers
  letI := IsFunction.of_mem gf
  have initial (p : V) (hp : p ∈ pieces) : g ↾ (domain p) = p := by
    have old := (parts p hp).2
    apply Eq.symm (function_eq_of_subset old (ClosedChoice.restriction_fn gf (parts p hp).1) ?_)
    intro z hz
    obtain ⟨i,hi,y,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function old z hz)
    exact kpair_mem_restrict_iff.mpr ⟨mem_sUnion_iff.mpr ⟨p,hp,hz⟩,hi⟩
  have equalAt {p i : V} (hp : p ∈ pieces) (hi : i ∈ domain p) : value g i = value p i := by
    have old := (parts p hp).2
    exact value_of_entry (mem_sUnion_iff.mpr ⟨p,hp,function_value_entry old hi⟩)
  refine ⟨mem_limit.mpr ⟨IsFunction.of_mem gf,domain_eq_of_mem_function gf,fun i hi => ?_,?_⟩,initial⟩
  · obtain ⟨p,hp,atI⟩ := covers i hi
    obtain ⟨a,le,t⟩ := threads p hp
    have ih : i ∈ a.val := t.length ▸ atI
    have same : g ↾ a.val = p := t.length ▸ initial p hp
    exact (coordinate_restrict gf le a.ordinal ih).symm ▸ (same.symm ▸ t.legal i ih)
  · intro c cut ord le
    have below : ord.toOrdinal < height := lt_of_le_of_ne le (fun eq => inverse (congrArg Ordinal.val eq ▸ cut))
    obtain ⟨p,hp,pc⟩ := covers c below
    obtain ⟨a,_,t⟩ := threads p hp
    have ca : ord.toOrdinal < a := by
      change c ∈ a.val
      exact t.length ▸ pc
    obtain ⟨b,hb,empty⟩ := t.support c cut ord (le_of_lt ca)
    exact ⟨b,hb,fun i hi late => (equalAt hp (t.length.symm ▸ (ca.le i hi))).trans (empty i hi late)⟩

end OpenTuring.SetTheory.Forcing.Iteration
