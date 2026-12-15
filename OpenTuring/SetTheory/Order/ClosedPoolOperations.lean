module
public import OpenTuring.SetTheory.Order.ClosedPools
public import OpenTuring.SetTheory.Order.FiniteSets
public import OpenTuring.SetTheory.Graphs.InjectionRetraction

/-! Set operations inside a closed pool, including all internally finite
subsets of the pool.  Finiteness is the host's injection predicate. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.ClosedPool

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {pool : V} (closed : ClosedPool order pool)

include closed

theorem finite {A : V} (small : InternallyFinite A) (inside : A ⊆ pool) : A ∈ pool := by
  classical
  by_cases populated : IsNonempty A
  · obtain ⟨n, natural, injection⟩ := small
    obtain ⟨graph, function, onto⟩ := surjection_of_cardLE populated injection
    rw [← onto]
    exact closed.range (closed.natural natural) (mem_function_of_mem_function_of_subset function inside)
  · have emptyA : A = ∅ := isEmpty_iff_eq_empty.mp (not_isNonempty_iff_isEmpty.mp populated)
    exact emptyA.symm ▸ closed.empty

theorem pairing {a b : V} (first : a ∈ pool) (second : b ∈ pool) : ({a, b} : V) ∈ pool := by
  have finite : InternallyFinite ({a, b} : V) := by
    apply ((InternallyFinite.empty (V := V)).insert b |>.insert a).mono
    intro x member
    rcases (by simpa only [mem_insert, mem_singleton_iff] using member : x = a ∨ x = b) with same | same
    · exact mem_insert.mpr (.inl same)
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl same)))
  apply closed.finite finite
  intro x member
  exact (by simpa only [mem_insert, mem_singleton_iff] using member : x = a ∨ x = b).elim
    (fun same => same.symm ▸ first) (fun same => same.symm ▸ second)

theorem singleton {a : V} (inside : a ∈ pool) : ({a} : V) ∈ pool := by
  have pair := closed.pairing inside inside
  simpa using pair

theorem sUnion {A : V} (inside : A ∈ pool) : (⋃ˢ A) ∈ pool := by
  apply closed.subsets (order.segment A) (closed.segments A inside)
  intro x member
  obtain ⟨a, aIn, xIn⟩ := mem_sUnion_iff.mp member
  exact (order.segment_spec x A).mpr (order.trans (order.membership xIn) (order.membership aIn))

theorem union {A B : V} (first : A ∈ pool) (second : B ∈ pool) : (A ∪ B) ∈ pool := by
  have result := closed.sUnion (closed.pairing first second)
  simpa using result

theorem insert {A x : V} (set : A ∈ pool) (element : x ∈ pool) : insert x A ∈ pool := by
  have result := closed.union (closed.singleton element) set
  exact result

theorem orderedPair {a b : V} (first : a ∈ pool) (second : b ∈ pool) : (⟨a, b⟩ₖ : V) ∈ pool :=
  closed.pairing (closed.singleton first) (closed.pairing first second)

theorem prod {A B : V} (first : A ∈ pool) (second : B ∈ pool) : (A ×ˢ B) ∈ pool := by
  let column (x : V) := ({x} : V) ×ˢ B
  have columnDefined : ℒₛₑₜ-function₁[V] column := by unfold column; definability
  have columns (x : V) (xIn : x ∈ A) : column x ∈ pool := by
    let pair (y : V) := (⟨x, y⟩ₖ : V)
    have pairDefined : ℒₛₑₜ-function₁[V] pair := by unfold pair; definability
    have mapped := closed.replacement second pair pairDefined (fun y yIn =>
      closed.orderedPair (closed.transitive.transitive A first x xIn)
        (closed.transitive.transitive B second y yIn))
    apply closed.subsets (repl pair pairDefined B) mapped
    intro p member
    obtain ⟨u, uIn, v, vIn, rfl⟩ := mem_prod_iff.mp member
    rw [mem_singleton_iff.mp uIn]
    exact (repl_spec pairDefined).mpr ⟨v, vIn, rfl⟩
  have family := closed.replacement first column columnDefined columns
  apply closed.subsets _ (closed.sUnion family)
  intro p member
  obtain ⟨x, xIn, y, yIn, rfl⟩ := mem_prod_iff.mp member
  exact mem_sUnion_iff.mpr ⟨column x, (repl_spec columnDefined).mpr ⟨x, xIn, rfl⟩,
    mem_prod_iff.mpr ⟨x, mem_singleton_iff.mpr rfl, y, yIn, rfl⟩⟩

end OpenTuring.SetTheory.Order.ClosedPool
