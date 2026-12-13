module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingDirectThreads

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Coding.SetElementarity

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The nontrivial entries of a flat forcing thread. A bounded graph at
a direct limit can be moved by a rank map independently of its padding. -/
noncomputable def eraseEmpty (p : V) : V := sep p (fun e : V => kpair.π₂ e ≠ ∅) (by definability)

@[expose] noncomputable def pad (b u : V) : V := u ∪ ((b \ domain u) ×ˢ ({∅} : V))

theorem eraseEmpty_reads {p i x : V} : (⟨i,x⟩ₖ : V) ∈ eraseEmpty p ↔ (⟨i,x⟩ₖ : V) ∈ p ∧ x ≠ ∅ := by
  simp only [eraseEmpty,mem_sep_iff,kpair.π₂_kpair]

theorem pad_eraseEmpty {p a B : V} (fn : p ∈ B ^ a) : pad a (eraseEmpty p) = p := by
  classical
  letI := IsFunction.of_mem fn
  apply mem_ext_iff.mpr
  intro z
  rw [pad,mem_union_iff]
  constructor
  · rintro (h | h)
    · exact (mem_sep_iff.mp h).1
    · obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod_iff.mp h
      obtain ⟨hi,absent⟩ := mem_sdiff_iff.mp hi
      have edge := function_value_entry fn hi
      have zero : value p i = ∅ := by
        by_contra active
        exact absent (mem_domain_of_kpair_mem (eraseEmpty_reads.mpr ⟨edge,active⟩))
      exact (zero.trans (mem_singleton_iff.mp hx).symm) ▸ edge
  · intro hz
    obtain ⟨i,hi,x,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn z hz)
    by_cases zero : x = ∅
    · apply Or.inr (mem_prod_iff.mpr ⟨i,mem_sdiff_iff.mpr ⟨hi,?_⟩,x,mem_singleton_iff.mpr zero,rfl⟩)
      rintro present
      obtain ⟨y,hit⟩ := mem_domain_iff.mp present
      obtain ⟨edge,active⟩ := eraseEmpty_reads.mp hit
      exact active ((IsFunction.unique edge hz).trans zero)
    · exact .inl (eraseEmpty_reads.mpr ⟨hz,zero⟩)

def eraseEmptyDef : SetTheorySemisentence 2 :=
  “u p. ∀ e, e ∈ u ↔ e ∈ p ∧ ∃ x, !kpair.π₂.dfn x e ∧ ¬!isEmpty x”

def padDef : SetTheorySemisentence 3 :=
  “p b u. ∃ d rem z s tail, !domain.dfn d u ∧ !sdiff.dfn rem b d ∧ !isEmpty z ∧ !singleton.dfn s z ∧
    !prod.dfn tail rem s ∧ !union.dfn p u tail”

private theorem empty_spec : Defined (fun e : Fin 1 → V => e 0 = ∅) isEmpty :=
  .mk fun e => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := e 0))

theorem eraseEmpty_defines : ℒₛₑₜ-function₁[V] eraseEmpty via eraseEmptyDef := by
  refine .mk fun e => ?_
  rw [mem_ext_iff]
  simp [eraseEmptyDef,eraseEmpty,mem_sep_iff,kpair.π₂.defined.iff,empty_spec.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem pad_defines : ℒₛₑₜ-function₂[V] pad via padDef := .mk fun e => by
  simp [padDef,pad,domain.defined.iff,sdiff.defined.iff,empty_spec.iff,singleton.defined.iff,prod.defined.iff,
    union.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem eraseEmpty_in_direct_rank {steps cuts p : V} (κ : Ordinal V) (direct : κ.val ∈ cuts)
    (rows : ∀ i ∈ κ.val, value steps i ∈ cumulativeLevel κ.val) (legal : p ∈ limitPoset steps cuts κ.val) :
    eraseEmpty p ∈ cumulativeLevel κ.val := by
  obtain ⟨b,_,small,padded⟩ := direct_thread_prefix κ direct rows legal
  obtain ⟨β,hβ,bound⟩ := (mem_cumulativeLevel κ).mp small
  apply (mem_cumulativeLevel κ).mpr ⟨β,hβ,fun z hz => bound z ?_⟩
  obtain ⟨hit,nonzero⟩ := mem_sep_iff.mp hz
  rcases mem_union_iff.mp (padded ▸ hit) with before | empty
  · exact before
  · obtain ⟨i,_,x,hx,rfl⟩ := mem_prod_iff.mp empty
    exact (nonzero (kpair.π₂_kpair _ _ |>.trans (mem_singleton_iff.mp hx))).elim

/-- If the map fixes the lower rank pointwise, the image of a full
direct-limit condition differs only in the length of its empty tail. -/
theorem map_direct_condition {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    {steps cuts p : V} (κ : Ordinal V) (direct : κ.val ∈ cuts)
    (rows : ∀ i ∈ κ.val, value steps i ∈ cumulativeLevel κ.val) (legal : p ∈ limitPoset steps cuts κ.val)
    (fixed : ∀ x ∈ cumulativeLevel κ.val, j x = x) : j p = pad (j κ.val) (eraseEmpty p) := by
  have eq := SetTheoryMap.preservesFunction elem pad_defines ![κ.val,eraseEmpty p]
  have stays := fixed _ (eraseEmpty_in_direct_rank κ direct rows legal)
  change j (pad κ.val (eraseEmpty p)) = pad (j κ.val) (j (eraseEmpty p)) at eq
  rwa [pad_eraseEmpty (mem_limit.mp legal).function,stays] at eq

/-- Restriction commutes with empty padding when the unpadded graph is
already supported below the restriction. -/
theorem pad_restrict {u a b : V} (fn : IsFunction u) (fits : domain u ⊆ a) (ab : a ⊆ b) :
    ((pad b u) ↾ a) = pad a u := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨old,i,hi,x,rfl⟩ := mem_restrict_iff.mp hz
    rcases mem_union_iff.mp old with hit | tail
    · exact mem_union_iff.mpr (.inl hit)
    · obtain ⟨di,dx⟩ := kpair_mem_iff.mp tail
      exact mem_union_iff.mpr (.inr (kpair_mem_iff.mpr ⟨mem_sdiff_iff.mpr ⟨hi,(mem_sdiff_iff.mp di).2⟩,dx⟩))
  · intro hz
    rcases mem_union_iff.mp hz with hit | tail
    · letI := fn
      obtain ⟨i,x,rfl⟩ := IsFunction.mem_eq_kpair hit
      exact kpair_mem_restrict_iff.mpr ⟨mem_union_iff.mpr (.inl hit),fits i (mem_domain_of_kpair_mem hit)⟩
    · obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod_iff.mp tail
      obtain ⟨ai,missing⟩ := mem_sdiff_iff.mp hi
      exact kpair_mem_restrict_iff.mpr ⟨mem_union_iff.mpr (.inr
        (kpair_mem_iff.mpr ⟨mem_sdiff_iff.mpr ⟨ab i ai,missing⟩,hx⟩)),ai⟩

/-- At the first direct block the lifted condition agrees with the
original condition on the old domain. -/
theorem first_direct_prefix {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    {steps cuts p : V} (κ : Ordinal V) (direct : κ.val ∈ cuts) (le : κ.val ⊆ j κ.val)
    (rows : ∀ i ∈ κ.val, value steps i ∈ cumulativeLevel κ.val) (legal : p ∈ limitPoset steps cuts κ.val)
    (fixed : ∀ x ∈ cumulativeLevel κ.val, j x = x) : ((j p) ↾ κ.val) = p := by
  letI := (mem_limit.mp legal).fn
  have only : eraseEmpty p ⊆ p := fun _ hz => (mem_sep_iff.mp hz).1
  have fn := IsFunction.ofSubset p (eraseEmpty p) only
  have fits : domain (eraseEmpty p) ⊆ κ.val := by
    intro i hi
    obtain ⟨x,edge⟩ := mem_domain_iff.mp hi
    exact (mem_of_mem_functions (mem_limit.mp legal).function (only _ edge)).1
  rw [map_direct_condition elem κ direct rows legal fixed,pad_restrict fn fits le,pad_eraseEmpty (mem_limit.mp legal).function]

end OpenTuring.SetTheory.Forcing.Iteration
