module
public import OpenTuring.SetTheory.Graphs.BoundedRelation

/-! Cardinal comparisons obtained from actual internal product graphs. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- An internally definable injective function on a bounded domain gives
an internal injection graph, even if its external carrier is ill-founded. -/
theorem cardLE_of_definable {A B : V} (f : V → V)
    (defined : ℒₛₑₜ-function₁[V] f)
    (bounded : ∀ x ∈ A, f x ∈ B)
    (injective : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) : A ≤# B := by
  let R (x y : V) := y = f x
  have relation : ℒₛₑₜ-relation[V] R := by unfold R; definability
  let graph := boundedRelationGraph A B R relation
  have function : graph ∈ B ^ A := boundedRelationGraph_function relation
    (fun x hx => ⟨f x, ⟨bounded x hx, rfl⟩, fun _ h => h.2⟩)
  refine ⟨graph, function, ?_⟩
  intro x y z hx hy
  obtain ⟨xIn, _, first⟩ := boundedRelationGraph_reads.mp hx
  obtain ⟨yIn, _, second⟩ := boundedRelationGraph_reads.mp hy
  exact injective x xIn y yIn (first.symm.trans second)

theorem cardLE_prod {A B C D : V} (left : A ≤# B) (right : C ≤# D) :
    A ×ˢ C ≤# B ×ˢ D := by
  obtain ⟨f, fFn, fInj⟩ := left
  obtain ⟨g, gFn, gInj⟩ := right
  let R (p q : V) := ∃ a b c d, p = ⟨a, c⟩ₖ ∧ q = ⟨b, d⟩ₖ ∧
    (⟨a, b⟩ₖ : V) ∈ f ∧ (⟨c, d⟩ₖ : V) ∈ g
  have defined : ℒₛₑₜ-relation[V] R := by unfold R; definability
  have function : boundedRelationGraph (A ×ˢ C) (B ×ˢ D) R defined ∈
      (B ×ˢ D) ^ (A ×ˢ C) := by
    apply boundedRelationGraph_function defined
    intro p hp
    obtain ⟨a, aIn, c, cIn, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨b, bIn, ab⟩ := exists_of_mem_function fFn a aIn
    obtain ⟨d, dIn, cd⟩ := exists_of_mem_function gFn c cIn
    refine ⟨⟨b, d⟩ₖ, ⟨by simpa using And.intro bIn dIn,
      a, b, c, d, rfl, rfl, ab, cd⟩, ?_⟩
    rintro q ⟨_, a', b', c', d', same, rfl, ab', cd'⟩
    obtain ⟨rfl, rfl⟩ := kpair_inj same
    have bEq := (exists_unique_of_mem_function fFn a aIn).unique ab' ab
    have dEq := (exists_unique_of_mem_function gFn c cIn).unique cd' cd
    simp only [bEq, dEq]
  refine ⟨_, function, ?_⟩
  intro p q r pr qr
  obtain ⟨_, _, a, b, c, d, rfl, rfl, ab, cd⟩ := boundedRelationGraph_reads.mp pr
  obtain ⟨_, _, a', b', c', d', rfl, same, ab', cd'⟩ := boundedRelationGraph_reads.mp qr
  obtain ⟨rfl, rfl⟩ := kpair_inj same
  rw [fInj a a' b ab ab', gInj c c' d cd cd']

theorem cardEQ_prod {A B C D : V} (left : A ≋ B) (right : C ≋ D) :
    (A ×ˢ C) ≋ (B ×ˢ D) :=
  ⟨cardLE_prod left.le right.le, cardLE_prod left.ge right.ge⟩

theorem cardLE_square (A : V) : A ≤# A ×ˢ A :=
  cardLE_of_definable (fun x => ⟨x, x⟩ₖ) (by definability)
    (fun x hx => by simpa using And.intro hx hx)
    (fun _ _ _ _ h => (kpair_inj h).1)

end OpenTuring.SetTheory.Graphs
