module
public import OpenTuring.SetTheory.Classes.GreedyOrdinalCoherence

/-! A definable unbounded ordinal class from least-extension attempts.
Separation applied to a hypothetical bounded class would give one final
attempt, which can itself be extended. All class definitions quantify over
sets; no class-choice or class-recursion hypothesis is used. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

theorem attempt_empty (e good : A) : N.OrdinalAttempt e good N.empty :=
  ⟨fun x hx => (N.empty_mem x hx).elim,fun x hx => (N.empty_mem x hx).elim⟩

theorem attempt_append {e good : A} {a gamma : V}
    (attempt : N.OrdinalAttempt e good a) (least : N.LeastExtension e good a gamma) :
    N.OrdinalAttempt e good (N.union₂ a (N.singleton gamma)) := by
  let extended := N.union₂ a (N.singleton gamma)
  have contents (x : V) : N.mem x extended ↔ N.mem x a ∨ x = gamma := by
    rw [N.mem_union₂,N.mem_singleton]
  have gammaOrdinal := least.1.1
  have below : ∀x, N.mem x a → N.mem x gamma := least.1.2.2.1
  constructor
  · intro x member
    rcases (contents x).mp member with inA | same
    · exact attempt.1 x inA
    · exact same ▸ ⟨gammaOrdinal,least.1.2.1⟩
  · intro x member
    rcases (contents x).mp member with inA | same
    · have prefixEq : N.inter extended x = N.inter a x := by
        apply N.operations.extensional
        intro z
        change N.mem z (N.inter extended x) ↔ N.mem z (N.inter a x)
        rw [N.mem_inter,N.mem_inter,contents]
        constructor
        · rintro ⟨inA' | eq,earlier⟩
          · exact ⟨inA',earlier⟩
          · subst z
            exact (gammaOrdinal.not_mem_self
              (gammaOrdinal.transitive x (below x inA) gamma earlier)).elim
        · rintro ⟨member,earlier⟩
          exact ⟨Or.inl member,earlier⟩
      rw [prefixEq]
      exact attempt.2 x inA
    · subst x
      have prefixEq : N.inter extended gamma = a := by
        apply N.operations.extensional
        intro z
        change N.mem z (N.inter extended gamma) ↔ N.mem z a
        rw [N.mem_inter,contents]
        constructor
        · rintro ⟨inA | same,earlier⟩
          · exact inA
          · exact (gammaOrdinal.not_mem_self (same ▸ earlier)).elim
        · intro inA
          exact ⟨Or.inl inA,below z inA⟩
      rw [prefixEq]
      exact least

theorem attempt_of_greedy_set {e good : A} {a : V}
    (contents : ∀x, N.mem x a ↔ N.GreedyOrdinal e good x) : N.OrdinalAttempt e good a := by
  constructor
  · intro x member
    obtain ⟨b,attempt,inB⟩ := (contents x).mp member
    exact attempt.1 x inB
  · intro gamma member
    obtain ⟨b,attempt,inB⟩ := (contents gamma).mp member
    have prefixEq : N.inter a gamma = N.inter b gamma := by
      apply N.operations.extensional
      intro x
      change N.mem x (N.inter a gamma) ↔ N.mem x (N.inter b gamma)
      rw [N.mem_inter,contents,N.attempt_prefix attempt inB]
    rw [prefixEq]
    exact attempt.2 gamma inB

/-- If every represented set of the ordinal class has a good strict extension,
the definable union of least-extension attempts is unbounded in the model's
ordinals. No external standardness assumption appears. -/
theorem greedyOrdinal_unbounded {e good : A}
    (extension : ∀a, N.OrdinalMembers e a → ∃gamma, N.ExtensionStep e good a gamma)
    (bound : V) (boundOrdinal : Ordinal N.mem bound) :
    ∃gamma, N.GreedyOrdinal e good gamma ∧ N.mem bound gamma := by
  classical
  apply Classical.byContradiction
  intro noLater
  have bounded (x : V) (member : N.GreedyOrdinal e good x) : N.mem x (N.succ bound) := by
    apply (N.mem_succ bound x).mpr
    rcases N.ordinal_compare (N.greedyOrdinal_ordinal member) boundOrdinal with below | same | later
    · exact Or.inl below
    · exact Or.inr same
    · exact (noLater ⟨x,member,later⟩).elim
  obtain ⟨a,rawSpec⟩ := N.separate [] (N.greedyOrdinal_def e good (n := 2) (i := 0)
    (by decide)) (N.succ bound) N.empty
  have contents (x : V) : N.mem x a ↔ N.GreedyOrdinal e good x :=
    (rawSpec x).trans ⟨And.right,fun member => ⟨bounded x member,member⟩⟩
  have attempt := N.attempt_of_greedy_set contents
  obtain ⟨gamma,least⟩ := N.leastExtension_exists (extension a attempt.1)
  have extended := N.attempt_append attempt least
  have newMember : N.GreedyOrdinal e good gamma := ⟨_,extended,
    (N.mem_union₂ _ _ gamma).mpr (Or.inr ((N.mem_singleton gamma gamma).mpr rfl))⟩
  have inA := (contents gamma).mpr newMember
  exact least.1.1.not_mem_self (least.1.2.2.1 gamma inA)

end OpenTuring.SquareRepresentation.SquareContext
