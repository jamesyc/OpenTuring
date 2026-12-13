module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOrbitLift
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.IterationOrder

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.RankForcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono cumulativeLevelDef cumulativeLevel_defines)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.Theory.I0.Iteration
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def reflExpr := OpenTuring.FirstOrder.MembershipFragment.lower reflectsRanksDef id Empty.elim

private theorem expr_eval (height critical : V) : reflExpr.eval (· ∈ ·) ![height,critical] ↔ ReflectsRanks height critical := by
  have lower := OpenTuring.FirstOrder.MembershipFragment.lower_eval (V := V) reflectsRanksDef id Empty.elim ![height,critical]
  apply Iff.trans _ (reflectsRanks_defines.iff ![height,critical])
  simpa only [reflExpr,Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1] using lower

@[expose] def IndestructibleReflection (height critical : V) : Prop :=
  ∀ Q ∈ cumulativeLevel critical, ∀ o ∈ cumulativeLevel critical, ∀ one,
    Iteration.OrderLaws Q o one → ForcesBelow Q o one reflExpr ![checkName one height,checkName one critical]

def assertionDef : SetTheorySemisentence 2 :=
  let force := forcesBelowDef reflExpr
  “h k. ∃ D, !cumulativeLevelDef D k ∧ ∀ Q ∈ D, ∀ o ∈ D, ∀ one,
    ((∀ p ∈ Q, !atDef o p p) ∧ (∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, !atDef o a b → !atDef o b c → !atDef o a c) ∧
      one ∈ Q ∧ ∀ p ∈ Q, !atDef o p one) →
      ∃ a b, !checksDef one h a ∧ !checksDef one k b ∧ !force Q o one a b”

theorem assertion_defined : ℒₛₑₜ-relation[V] IndestructibleReflection via assertionDef := by
  have force := forcesBelow_pair_defines (V := V) reflExpr
  exact .mk fun v => by simp [assertionDef,IndestructibleReflection,Iteration.OrderLaws,Refines,cumulativeLevel_defines.iff,
    checks_defines.iff,←checkName_iff,at_defines.iff,at_iff_mem_kpair,force.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem law [Countable V] {Q o one height critical : V} (h : Iteration.OrderLaws Q o one) :
    ForcesBelow Q o one reflExpr ![checkName one height,checkName one critical] ↔
      ∀ H : GroundGeneric Q (Refines o),
        letI := generic_extension_zf h.2.1 H h.1 h.2.2.1 h.2.2.2
        ReflectsRanks (check h.2.1 H h.1 one height) (check h.2.1 H h.1 one critical) := by
  rw [below_iff_every_generic h.2.1 h.1 h.2.2.1]
  have test (H : GroundGeneric Q (Refines o)) :
      letI := generic_extension_zf h.2.1 H h.1 h.2.2.1 h.2.2.2
      reflExpr.eval (quotientMembership h.2.1 H h.1) (Quotient.mk (nameSetoid h.2.1 H h.1) ∘ ![checkName one height,checkName one critical]) ↔
        ReflectsRanks (check h.2.1 H h.1 one height) (check h.2.1 H h.1 one critical) := by
    letI := generic_extension_zf h.2.1 H h.1 h.2.2.1 h.2.2.2
    rw [Matrix.fun_eq_vec_two (Quotient.mk (nameSetoid h.2.1 H h.1) ∘ ![checkName one height,checkName one critical])]
    exact expr_eval (check h.2.1 H h.1 one height) (check h.2.1 H h.1 one critical)
  constructor
  · intro all H
    obtain ⟨p,hp⟩ := H.inhabited
    exact (test H).mp (all H (H.weakens hp h.2.2.1 (h.2.2.2 p (H.condition _ hp))))
  · intro all H _
    exact (test H).mpr (all H)

theorem IndestructibleReflection.in_generic [Countable V] {height critical Q o one : V}
    (ind : IndestructibleReflection height critical) (q : Q ∈ cumulativeLevel critical) (order : o ∈ cumulativeLevel critical)
    (laws : Iteration.OrderLaws Q o one) (H : GroundGeneric Q (Refines o)) :
    letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
    ReflectsRanks (check laws.2.1 H laws.1 one height) (check laws.2.1 H laws.1 one critical) :=
  (law laws).mp (ind Q q o order one laws) H

/-- The same fixed forcing formula transfers along the entire internally
indexed critical sequence by induction in the ground. -/
theorem indestructible_orbit [Countable V] {height critical s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : ClassOrbit height critical s j) (seq : Seq s)
    (ωsmall : (ω : V) ∈ critical) (cl : OpenTuring.SetTheory.Rank.SuccClosed orbit.criticalOrdinal.toOrdinal)
    (reg : RegularLength critical) (supply : ∀ b ∈ height, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ.val ∈ height ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ critical ∈ μ.val) :
    ∀ n ∈ (ω : V), IndestructibleReflection height (znth s n) := by
  have d := (assertion_defined (V := V)).to_definable
  apply naturalNumber_induction (fun n => IndestructibleReflection height (znth s n)) (by definability)
  · rw [orbit.first]
    intro Q q o ho one laws
    apply (law laws).mpr
    intro H
    apply small_forcing_at_critical elem orbit seq ωsmall cl reg q ho _ laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
    intro b hb
    obtain ⟨μ,bm,mh,mc,mr,km⟩ := supply b hb
    exact ⟨μ,bm,mh,mc,mr,cumulativeLevel_mono (show orbit.criticalOrdinal.toOrdinal ≤ μ from le_of_lt km) _ q⟩
  · intro n hn ih
    have next : IndestructibleReflection (j height) (j (znth s n)) :=
      (SetTheoryMap.relation elem assertion_defined ![height,znth s n]).mp ih
    rwa [orbit.fixedHeight,orbit.shift n hn] at next

end OpenTuring.SetTheory.Forcing.RankForcing
