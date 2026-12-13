module
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierLimitWellFounded

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def UnstableOrdinal (H maps a : V) : Prop :=
  a ∈ H ∧ IsOrdinal a ∧ ∀ n ∈ (ω : V), ∃ m ∈ (ω : V), n ∈ m ∧ value (znth maps m) a ≠ a

def unstableOrdinalDef : SetTheorySemisentence 3 :=
  “H maps a. a ∈ H ∧ !IsOrdinal.dfn a ∧ ∃ N, !isω N ∧ ∀ n ∈ N, ∃ m ∈ N,
    n ∈ m ∧ ∃ f, !znth.dfn f maps m ∧ ¬!value.dfn a f a”

theorem unstableOrdinal_defines : ℒₛₑₜ-relation₃[V] UnstableOrdinal via unstableOrdinalDef :=
  .mk fun v => by simp [unstableOrdinalDef, UnstableOrdinal, IsOrdinal.defined.iff, ω.defined.iff,
    znth.defined.iff, value.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const, ne_eq, eq_comm]

private theorem unstable_shift {H maps tail a : V}
    (shift : ∀ n ∈ (ω : V), znth tail n = znth maps (SetTheory.succ n)) :
    UnstableOrdinal H maps a ↔ UnstableOrdinal H tail a := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro moves n hn
    obtain ⟨m, hm, before, move⟩ := moves _ (ω_succ_closed hn)
    rcases natural_zero_or_succ m hm with rfl | ⟨k, hk, rfl⟩
    · rw [zero_def] at before
      exact (not_mem_empty before).elim
    · have below : n ∈ k := by
        rcases mem_succ_iff.mp before with same | less
        · exact same ▸ mem_succ_self n
        · exact (IsOrdinal.nat hk).toIsTransitive.transitive _ less _ (mem_succ_self n)
      exact ⟨k, hk, below, by rwa [shift k hk]⟩
  · intro moves n hn
    obtain ⟨m, hm, before, move⟩ := moves n hn
    exact ⟨SetTheory.succ m, ω_succ_closed hm, mem_succ_iff.mpr (.inr before), (shift m hm) ▸ move⟩

@[expose] def LeastUnstableOrdinal (H maps a : V) : Prop :=
  UnstableOrdinal H maps a ∧ ∀ b ∈ a, ¬UnstableOrdinal H maps b

def leastUnstableOrdinalDef : SetTheorySemisentence 3 :=
  “H maps a. !unstableOrdinalDef H maps a ∧ ∀ b ∈ a, ¬!unstableOrdinalDef H maps b”

theorem leastUnstableOrdinal_defines : ℒₛₑₜ-relation₃[V] LeastUnstableOrdinal via leastUnstableOrdinalDef :=
  .mk fun v => by simp [leastUnstableOrdinalDef, LeastUnstableOrdinal, unstableOrdinal_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem least_unstable_moves {j : V → V} (elementary : Elementary (fun a b : V => a ∈ b) j)
    {H maps tail a : V} (fixedHull : j H = H) (movesDiagram : j maps = tail)
    (least : LeastUnstableOrdinal H maps a) : LeastUnstableOrdinal H tail (j a) := by
  have moved := (SetTheoryMap.relation elementary leastUnstableOrdinal_defines ![H,maps,a]).mp least
  change LeastUnstableOrdinal (j H) (j maps) (j a) at moved
  rwa [fixedHull, movesDiagram] at moved

private theorem least_unstable_unique {H maps a b : V}
    (one : LeastUnstableOrdinal H maps a) (two : LeastUnstableOrdinal H maps b) : a = b := by
  rcases lt_trichotomy one.1.2.1.toOrdinal two.1.2.1.toOrdinal with lt | eq | gt
  · exact (two.2 a lt one.1).elim
  · exact congrArg Ordinal.val eq
  · exact (one.2 b gt two.1).elim

/-- A counterexample on a fixed hull would have a least ordinal.
Shifting the canonical diagram preserves that least ordinal, so it
is fixed at every time, contradicting its choice. -/
theorem fixed_hull_ordinals_eventually_stable {H history : V} (shifts : CarrierTailHistory history)
    (advance : ∀ n ∈ (ω : V), ∀ a, LeastUnstableOrdinal H (znth history n) a →
      LeastUnstableOrdinal H (znth history (SetTheory.succ n)) (value (znth (znth history n) 0) a)) :
    ∀ a ∈ H, IsOrdinal a → ∃ n ∈ (ω : V), ∀ m ∈ (ω : V),
      n ∈ m → value (znth (znth history 0) m) a = a := by
  have noBad : ¬∃ a, UnstableOrdinal H (znth history 0) a := by
    rintro ⟨x, moves⟩
    let bad (a : V) := UnstableOrdinal H (znth history 0) a
    have defined : ℒₛₑₜ-predicate[V] bad := by
      letI := (unstableOrdinal_defines (V := V)).to_definable
      unfold bad
      definability
    obtain ⟨a, moving, minimal⟩ := exists_minimal bad defined ⟨moves.2.1.toOrdinal, moves⟩
    have first : LeastUnstableOrdinal H (znth history 0) a.val :=
      ⟨moving, fun b before badB => not_lt_of_ge (minimal (IsOrdinal.of_mem before).toOrdinal badB) before⟩
    let leastAt (n : V) := LeastUnstableOrdinal H (znth history n) a.val
    have leastDef : ℒₛₑₜ-predicate[V] leastAt := by
      letI := (leastUnstableOrdinal_defines (V := V)).to_definable
      unfold leastAt
      definability
    have sameLeast : ∀ n ∈ (ω : V), leastAt n := by
      apply naturalNumber_induction leastAt leastDef first
      intro n hn least
      refine ⟨(unstable_shift (shifts n hn)).mp least.1, fun b hb moves => ?_⟩
      exact least.2 b hb ((unstable_shift (shifts n hn)).mpr moves)
    obtain ⟨m, hm, _, changes⟩ := first.1.2.2 0 zero_mem_ω
    have stays := least_unstable_unique (advance m hm _ (sameLeast m hm)) (sameLeast _ (ω_succ_closed hm))
    rw [← (carrier_tail_facts H m hm history shifts).1] at stays
    exact changes stays
  intro a ha ordinal
  by_contra missing
  apply noBad
  refine ⟨a, ha, ordinal, fun n hn => ?_⟩
  by_contra noMoves
  exact missing ⟨n, hn, fun m hm later => by
    by_contra ne
    exact noMoves ⟨m, hm, later, ne⟩⟩

end OpenTuring.Theory.I0.Iteration
