module
public import OpenTuring.SetTheory.Graphs.CardinalInsertion
public import OpenTuring.SetTheory.Order.FiniteCardinal

/-! Internally finite sets, defined by internal injections into a model
natural number.  Closure is proved by the model's natural-number induction. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def InternallyFinite (A : V) : Prop := ∃ n ∈ (ω : V), A ≤# n

theorem internallyFinite_defined : ℒₛₑₜ-predicate[V] (InternallyFinite : V → Prop) := by
  unfold InternallyFinite
  definability

namespace InternallyFinite

theorem of_injection {A B : V} (finite : InternallyFinite B) (injection : A ≤# B) :
    InternallyFinite A := by
  obtain ⟨n, natural, bound⟩ := finite
  exact ⟨n, natural, injection.trans bound⟩

theorem mono {A B : V} (finite : InternallyFinite B) (subset : A ⊆ B) :
    InternallyFinite A := finite.of_injection (cardLE_of_subset subset)

theorem empty : InternallyFinite (∅ : V) := ⟨∅, empty_mem_ω, CardLE.refl _⟩

theorem natural {n : V} (nat : n ∈ (ω : V)) : InternallyFinite n := ⟨n, nat, CardLE.refl _⟩

theorem insert {A : V} (finite : InternallyFinite A) (a : V) : InternallyFinite (insert a A) := by
  obtain ⟨n, nat, bound⟩ := finite
  exact ⟨SetTheory.succ n, ω_succ_closed nat, cardLE_insert (mem_irrefl n) bound⟩

theorem union {A B : V} (left : InternallyFinite A) (right : InternallyFinite B) :
    InternallyFinite (A ∪ B) := by
  classical
  let P (n : V) := ∀ B, B ≤# n → ∀ A, InternallyFinite A → InternallyFinite (A ∪ B)
  have predicate : ℒₛₑₜ-predicate[V] P := by
    let finiteDef := internallyFinite_defined (V := V)
    unfold P
    definability
  have all : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction P predicate
    · intro B injection A finite
      have emptyB : B = ∅ := by
        apply mem_ext_iff.mpr
        intro x
        constructor
        · intro hx
          obtain ⟨graph, fn, _⟩ := injection
          obtain ⟨y, hy, _⟩ := exists_of_mem_function fn x hx
          exact (not_mem_empty (by simpa only [zero_def] using hy)).elim
        · exact fun h => (not_mem_empty h).elim
      simpa only [emptyB, union_empty] using finite
    · intro n _ previous B injection A finite
      obtain ⟨graph, fn, unique⟩ := injection
      let small := sep B (fun x => value graph x ≠ n) (by definability)
      have smallSpec (x : V) : x ∈ small ↔ x ∈ B ∧ value graph x ≠ n := mem_sep_iff
      have smallBound : small ≤# n := by
        apply cardLE_of_definable (value graph) (by definability)
        · intro x hx
          obtain ⟨xIn, omitted⟩ := (smallSpec x).mp hx
          exact (mem_succ_iff.mp (mem_of_mem_functions fn (function_value_entry fn xIn)).2).resolve_left omitted
        · intro x hx y hy same
          exact unique x y _ (same ▸ function_value_entry fn ((smallSpec x).mp hx).1)
            (function_value_entry fn ((smallSpec y).mp hy).1)
      have smaller : InternallyFinite (A ∪ small) := previous small smallBound A finite
      by_cases last : ∃ b ∈ B, value graph b = n
      · obtain ⟨b, bIn, bValue⟩ := last
        apply (smaller.insert b).mono
        intro x hx
        rcases mem_union_iff.mp hx with inA | inB
        · exact mem_insert.mpr (.inr (mem_union_iff.mpr (.inl inA)))
        · by_cases omitted : value graph x = n
          · have same : x = b := unique x b n (omitted ▸ function_value_entry fn inB)
              (bValue ▸ function_value_entry fn bIn)
            exact mem_insert.mpr (.inl same)
          · exact mem_insert.mpr (.inr (mem_union_iff.mpr (.inr ((smallSpec x).mpr ⟨inB, omitted⟩))))
      · apply smaller.mono
        intro x hx
        rcases mem_union_iff.mp hx with inA | inB
        · exact mem_union_iff.mpr (.inl inA)
        · exact mem_union_iff.mpr (.inr ((smallSpec x).mpr ⟨inB, fun same => last ⟨x, inB, same⟩⟩))
  obtain ⟨n, natural, bound⟩ := right
  exact all n natural B bound A left

theorem column {A : V} (finite : InternallyFinite A) (b : V) :
    InternallyFinite (A ×ˢ {b}) := by
  apply finite.of_injection
  apply cardLE_of_definable kpair.π₁ (by definability)
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    simpa only [kpair.π₁_kpair] using hx
  · intro p hp q hq same
    obtain ⟨x, _, y, hy, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨z, _, w, hw, rfl⟩ := mem_prod_iff.mp hq
    have xEq : x = z := by simpa only [kpair.π₁_kpair] using same
    rw [xEq, mem_singleton_iff.mp hy, mem_singleton_iff.mp hw]

theorem natural_product {n m : V} (nNat : n ∈ (ω : V)) (mNat : m ∈ (ω : V)) :
    InternallyFinite (n ×ˢ m) := by
  have all : ∀ m ∈ (ω : V), InternallyFinite (n ×ˢ m) := by
    apply naturalNumber_induction
    · let finiteDef := internallyFinite_defined (V := V)
      definability
    · simpa only [zero_def, prod_empty] using (empty (V := V))
    · intro m _ previous
      have split : n ×ˢ SetTheory.succ m = (n ×ˢ m) ∪ (n ×ˢ {m}) := by
        apply mem_ext_iff.mpr
        intro p
        simp only [mem_prod_iff, mem_succ_iff, mem_union_iff, mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, y, hy, rfl⟩
          rcases hy with same | hy
          · exact .inr ⟨x, hx, y, same, rfl⟩
          · exact .inl ⟨x, hx, y, hy, rfl⟩
        · rintro (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, same, rfl⟩)
          · exact ⟨x, hx, y, .inr hy, rfl⟩
          · exact ⟨x, hx, y, .inl same, rfl⟩
      rw [split]
      exact previous.union ((natural nNat).column m)
  exact all m mNat

theorem prod {A B : V} (left : InternallyFinite A) (right : InternallyFinite B) :
    InternallyFinite (A ×ˢ B) := by
  obtain ⟨n, nNat, first⟩ := left
  obtain ⟨m, mNat, second⟩ := right
  exact (natural_product nNat mNat).of_injection (cardLE_prod first second)

end InternallyFinite
end OpenTuring.SetTheory.Order
