module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.IterationOrder

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem append_last {steps cuts : V} {i : Ordinal V} {p x : V}
    (t : Thread steps cuts i.val p) :
    let f := insert (⟨i.val,x⟩ₖ : V) p
    IsFunction f ∧ domain f = i.succ.val ∧ (f ↾ i.val) = p ∧ value f i.val = x := by
  letI := t.fn
  have fresh : i.val ∉ domain p := t.length.symm ▸ mem_irrefl i.val
  letI := IsFunction.insert p i.val x fresh
  refine ⟨inferInstance,?_,?_,value_of_entry (mem_insert.mpr (.inl rfl))⟩
  · rw [domain_insert,t.length]
    rfl
  · rw [restrict_insert_kpair_eq_restrict_of_not_mem (mem_irrefl i.val)]
    exact IsFunction.restrict_eq_self p i.val (t.length ▸ subset_refl _)

private theorem append_thread {steps cuts : V} {i : Ordinal V} {p x : V}
    (hp : Thread steps cuts i.val p) (hc : i.succ.val ∉ cuts) (entry : (⟨p,x⟩ₖ : V) ∈ value steps i.val) :
    Thread steps cuts i.succ.val (insert (⟨i.val,x⟩ₖ : V) p) := by
  let f := insert (⟨i.val,x⟩ₖ : V) p
  obtain ⟨ff,dom,initial,last⟩ := append_last (x := x) hp
  letI := ff
  have fn : f ∈ range f ^ i.succ.val := dom ▸ IsFunction.mem_function f
  refine ⟨ff,dom,fun a ha => ?_,?_⟩
  · rcases mem_succ_iff.mp ha with rfl | early
    · simpa only [coordinate,initial,last] using entry
    · exact (coordinate_restrict fn (le_of_lt i.lt_succ : i ≤ i.succ) i.ordinal early) ▸
        (initial.symm ▸ hp.legal a early)
  · intro α cut ord small
    have lt : ord.toOrdinal < i.succ := lt_of_le_of_ne small (fun eq => hc (congrArg Ordinal.val eq ▸ cut))
    have le : ord.toOrdinal ≤ i := by
      rcases mem_succ_iff.mp lt with eq | mem
      · change α = i.val at eq
        change α ⊆ i.val
        rw [eq]
      · exact le_of_lt (show ord.toOrdinal < i from mem)
    obtain ⟨b,hb,bound⟩ := hp.support α cut ord le
    refine ⟨b,hb,fun k hk late => ?_⟩
    have atK := ClosedChoice.restricted_value fn (le_of_lt i.lt_succ : i ≤ i.succ) (le k hk)
    exact atK.symm.trans (initial.symm ▸ bound k hk late)

private theorem recover_append {p steps cuts : V} {i : Ordinal V} (h : Thread steps cuts i.succ.val p) :
    insert (⟨i.val,value p i.val⟩ₖ : V) (p ↾ i.val) = p := by
  let fn := h.function
  letI := h.fn
  apply SetTheory.subset_antisymm
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact function_value_entry fn (mem_succ_self i.val)
    · exact restrict_subset p i.val z hz
  · intro z hz
    obtain ⟨k,hk,y,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn z hz)
    rcases mem_succ_iff.mp hk with rfl | early
    · exact mem_insert.mpr (.inl (congrArg (fun x : V => (⟨i.val,x⟩ₖ : V)) (value_of_entry hz).symm))
    · exact mem_insert.mpr (.inr (kpair_mem_restrict_iff.mpr ⟨hz,early⟩))

variable [Countable V] {cuts widths ranks : V} {height : Ordinal V}
variable (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
variable (width : ∀ i ∈ height.val, (∅ : V) ∈ value widths i)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

include nonzero in
/-- The last coordinate identifies a flat successor thread with its
two-step forcing condition. Restriction recovers the entire initial. -/
theorem History.successor_iso_below (i : Ordinal V) (hi : i < height) (cut : i.succ.val ∉ cuts)
    (positive : ∀ k ∈ i.val, (∅ : V) ∈ value widths k) :
    ∃ f ∈ value S i.val ^ P[i.succ.val], (∀ p ∈ P[i.succ.val], value f p = coordinate p i.val) ∧
      range f = value S i.val ∧
      (∀ p ∈ P[i.succ.val], ∀ q ∈ P[i.succ.val], value f p = value f q → p = q) ∧
      ∀ p ∈ P[i.succ.val], ∀ q ∈ P[i.succ.val], Refines (R[i.succ.val]) p q ↔
        Refines (value O i.val) (value f p) (value f q) := by
  let full := P[i.succ.val]
  let A := rankLevyName (P[i.val]) (R[i.val]) (topThread i.val) (value widths i.val) (value ranks i.val)
  have ps : value S i.val = successorPoset (P[i.val]) (R[i.val]) A := by
    rw [h.poset_at hi]; simp only [stageAt,kpair.π₁_kpair]; rfl
  have os : value O i.val = successorOrder (P[i.val]) (R[i.val]) A := by
    rw [h.order_at hi]; simp only [stageAt,kpair.π₂_kpair]; rfl
  have law := h.order_laws_below nonzero i (le_of_lt hi) positive
  let f := functionGraphOver full (fun p : V => coordinate p i.val)
    (DefinableFunction₂.comp (F := coordinate) (hF := coordinate_defines.to_definable) (DefinableFunction.projection 0) (DefinableFunction.const _))
  have endIn (p : V) (hp : p ∈ full) : coordinate p i.val ∈ value S i.val :=
    (mem_limit.mp hp).legal i.val (mem_succ_self i.val)
  have fn : f ∈ value S i.val ^ full := functionGraphOver_function _ _ _ _ endIn
  letI := IsFunction.of_mem fn
  have reads (p : V) (hp : p ∈ full) : value f p = coordinate p i.val :=
    value_of_entry ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hp,rfl⟩)
  refine ⟨f,fn,reads,subset_antisymm (range_subset_of_mem_function fn) ?_,?_,?_⟩
  · intro z hz
    have pair : z ∈ (P[i.val]) ×ˢ (℘ (nameEntries (P[i.val]) A)) := by
      have h' := ps ▸ hz
      exact successorPoset_subset _ _ _ z h'
    obtain ⟨p,hp,x,_,rfl⟩ := mem_prod_iff.mp pair
    let g := insert (⟨i.val,x⟩ₖ : V) p
    have th := mem_limit.mp hp
    obtain ⟨_,_,initial,last⟩ := append_last (x := x) th
    have same : coordinate g i.val = (⟨p,x⟩ₖ : V) := by simp only [g,coordinate,initial,last]
    exact mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ _ _).mpr ⟨mem_limit.mpr (append_thread th cut hz),same.symm⟩)
  · intro p hp q hq eq
    obtain ⟨initial,last⟩ := kpair_inj ((reads p hp).symm.trans (eq.trans (reads q hq)))
    exact (recover_append (mem_limit.mp hp)).symm.trans (by rw [initial,last]; exact recover_append (mem_limit.mp hq))
  · intro p hp q hq
    have tp := mem_limit.mp hp
    have tq := mem_limit.mp hq
    rw [reads p hp,reads q hq,limitOrder_reads tp tq]
    refine ⟨fun all => all i.val (mem_succ_self i.val),fun last k hk => ?_⟩
    rcases mem_succ_iff.mp hk with rfl | early
    · exact last
    · have initial := ((successorOrder_reads law.2.1 law.1 law.2.2.1 law.2.2.2 (ps ▸ endIn p hp) (ps ▸ endIn q hq)).mp (os ▸ last)).1
      simp only [coordinate,kpair.π₁_kpair] at initial
      have le := le_of_lt i.lt_succ
      have atK := (limitOrder_reads (tp.restrict le i.ordinal) (tq.restrict le i.ordinal)).mp initial k early
      simpa only [coordinate_restrict tp.function le i.ordinal early,coordinate_restrict tq.function le i.ordinal early] using atK

end OpenTuring.SetTheory.Forcing.Iteration
