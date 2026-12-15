module
public import OpenTuring.SetTheory.Collapse.OrdinalOrder
public import OpenTuring.SetTheory.Graphs.Conditional

/-! The standard well-order of an ordinal square: compare the largest
coordinate first, then the two coordinates lexicographically. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Collapse OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def squareShell (p : V) : V := by
  classical
  exact if kpair.π₁ p ⊆ kpair.π₂ p then kpair.π₂ p else kpair.π₁ p

theorem squareShell_defined : ℒₛₑₜ-function₁[V] (squareShell : V → V) := by
  classical
  exact conditional_definable (by definability) (by definability) (by definability)

theorem squareShell_pair (a b : V) : squareShell (⟨a, b⟩ₖ : V) = a ∨
    squareShell (⟨a, b⟩ₖ : V) = b := by
  classical
  by_cases order : a ⊆ b <;> simp [squareShell, order]

theorem squareShell_ordinal {a b : V} (aOrd : IsOrdinal a) (bOrd : IsOrdinal b) :
    IsOrdinal (squareShell (⟨a, b⟩ₖ : V)) := by
  rcases squareShell_pair a b with same | same
  · exact same.symm ▸ aOrd
  · exact same.symm ▸ bOrd

theorem squareShell_contains {a b : V} (aOrd : IsOrdinal a) (bOrd : IsOrdinal b) :
    a ⊆ squareShell (⟨a, b⟩ₖ : V) ∧ b ⊆ squareShell (⟨a, b⟩ₖ : V) := by
  classical
  by_cases first : a ⊆ b
  · simp only [squareShell, kpair.π₁_kpair, kpair.π₂_kpair, ite_eq_left first]
    exact ⟨first, subset_refl _⟩
  · have other : b ⊆ a := by
      rcases le_total aOrd.toOrdinal bOrd.toOrdinal with h | h
      · exact (first h).elim
      · exact h
    simp only [squareShell, kpair.π₁_kpair, kpair.π₂_kpair, ite_eq_right first]
    exact ⟨subset_refl _, other⟩

theorem squareShell_member {a b k : V} (aIn : a ∈ k) (bIn : b ∈ k) :
    squareShell (⟨a, b⟩ₖ : V) ∈ k := by
  rcases squareShell_pair a b with same | same
  · exact same.symm ▸ aIn
  · exact same.symm ▸ bIn

def SquareBefore (p q : V) : Prop :=
  squareShell p ∈ squareShell q ∨ squareShell p = squareShell q ∧ LexPair p q

theorem squareBefore_defined : ℒₛₑₜ-relation[V] (SquareBefore : V → V → Prop) := by
  let shellDef := squareShell_defined (V := V)
  let lexDef := lexPair_definable (V := V)
  unfold SquareBefore
  definability

theorem square_well_order (k : Ordinal V) (A : V) (included : A ⊆ (k : V) ×ˢ (k : V)) :
    InternallyWellFounded A SquareBefore ∧
      (∀ p ∈ A, ∀ q ∈ A, SquareBefore p q ∨ p = q ∨ SquareBefore q p) := by
  have shellOrd (p : V) (pIn : p ∈ A) : IsOrdinal (squareShell p) := by
    obtain ⟨a, aIn, b, bIn, rfl⟩ := mem_prod_iff.mp (included p pIn)
    exact squareShell_ordinal (k.ordinal.of_mem aIn) (k.ordinal.of_mem bIn)
  obtain ⟨lexFounded, lexLinear⟩ := product_well_order k k A included
  constructor
  · intro S sIn populated
    let P (m : V) := ∃ p ∈ S, squareShell p = m
    let shellDef := squareShell_defined (V := V)
    have pDef : ℒₛₑₜ-predicate[V] P := by unfold P; definability
    obtain ⟨seed, seedIn⟩ := populated.nonempty
    obtain ⟨m, ⟨p, pIn, pShell⟩, leastShell⟩ := exists_minimal P pDef
      ⟨(shellOrd seed (sIn seed seedIn)).toOrdinal, seed, seedIn, rfl⟩
    let slice := sep S (fun p => squareShell p = (m : V)) (by definability)
    have sliceSpec (p : V) : p ∈ slice ↔ p ∈ S ∧ squareShell p = (m : V) := mem_sep_iff
    have sliceIn : slice ⊆ A := fun p hp => sIn p ((sliceSpec p).mp hp).1
    have hasSlice : IsNonempty slice := ⟨p, (sliceSpec p).mpr ⟨pIn, pShell⟩⟩
    obtain ⟨q, qIn, leastLex⟩ := lexFounded slice sliceIn hasSlice
    obtain ⟨qInS, qShell⟩ := (sliceSpec q).mp qIn
    refine ⟨q, qInS, fun r rIn earlier => ?_⟩
    rcases earlier with below | ⟨same, lex⟩
    · have forbidden : squareShell r ∈ (m : V) := qShell ▸ below
      exact not_lt_of_ge (leastShell (shellOrd r (sIn r rIn)).toOrdinal ⟨r, rIn, rfl⟩) forbidden
    · exact leastLex r ((sliceSpec r).mpr ⟨rIn, same.trans qShell⟩) lex
  · intro p pIn q qIn
    rcases lt_trichotomy (shellOrd p pIn).toOrdinal (shellOrd q qIn).toOrdinal with
      before | same | after
    · exact .inl (.inl before)
    · have sameShell := congrArg Ordinal.val same
      rcases lexLinear p pIn q qIn with before | equal | after
      · exact .inl (.inr ⟨sameShell, before⟩)
      · exact .inr (.inl equal)
      · exact .inr (.inr (.inr ⟨sameShell.symm, after⟩))
    · exact .inr (.inr (.inl after))

theorem square_predecessor_bound {k p q : V} (ordinal : IsOrdinal k)
    (pIn : p ∈ k ×ˢ k) (qIn : q ∈ k ×ˢ k) (before : SquareBefore p q) :
    p ∈ SetTheory.succ (squareShell q) ×ˢ SetTheory.succ (squareShell q) := by
  obtain ⟨a, aIn, b, bIn, rfl⟩ := mem_prod_iff.mp pIn
  obtain ⟨c, cIn, d, dIn, rfl⟩ := mem_prod_iff.mp qIn
  have aOrd := ordinal.of_mem aIn
  have bOrd := ordinal.of_mem bIn
  have qOrd := squareShell_ordinal (ordinal.of_mem cIn) (ordinal.of_mem dIn)
  have compare : squareShell (⟨a, b⟩ₖ : V) ⊆ squareShell (⟨c, d⟩ₖ : V) := by
    rcases before with below | ⟨same, _⟩
    · exact qOrd.transitive _ below
    · exact subset_of_eq same
  have bounds := squareShell_contains aOrd bOrd
  have member (x : V) (xOrd : IsOrdinal x) (included : x ⊆ squareShell (⟨c, d⟩ₖ : V)) :
      x ∈ SetTheory.succ (squareShell (⟨c, d⟩ₖ : V)) := by
    let _ := xOrd
    let _ := qOrd
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp included)
  exact mem_prod_iff.mpr ⟨a, member a aOrd (subset_trans bounds.1 compare),
    b, member b bOrd (subset_trans bounds.2 compare), rfl⟩

end OpenTuring.SetTheory.Order
