module
public import OpenTuring.SetTheory.Graphs.FoundationSyntax
public import Foundation.FirstOrder.SetTheory.BST.BST
public import Foundation.FirstOrder.SetTheory.Basic.Misc
public import Foundation.FirstOrder.SetTheory.Basic.Model
public import Foundation.FirstOrder.SetTheory.FunctionSet
public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.Z.Z
public import Foundation.FirstOrder.Tarski.Basic
public import Foundation.FirstOrder.Tarski.Definability
public import Foundation.Syntax.Predicate.Rew
public import Foundation.Vorspiel.Matrix
public import OpenTuring.SetTheory.Coding.AssignmentCode
public import OpenTuring.SetTheory.Coding.CodedElementarity
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.SetTheory.Choice.CodedClosedChoice
public import OpenTuring.SetTheory.Choice.DependentChoice
public import OpenTuring.SetTheory.Rank.FoundationRankChoice
public import OpenTuring.SetTheory.Rank.CodedEmbedding
public import OpenTuring.SetTheory.Graphs.FunctionFamilies
public import Init.Core
public import Init.Prelude
public import Mathlib.Basic.ExistsUnique
public import Mathlib.Data.Fin.VecNotation
public import OpenTuring.SetTheory.Rank.FoundationSemantics

@[expose] public section

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
namespace OpenTuring.SetTheory.OrdinalChoice
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines At_definable at_iff_mem_kpair codedElementaryDef codedElementary_defines CodedElementary)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Graphs (functionGraph functionGraph_defines)

open OpenTuring.SetTheory.Graphs (historySpace mem_historySpace)

/-- Dependent choice of ordinal length. The successor relation can read
the entire earlier history. This is the relation formulation of λ-DC in
Schlutzenberg's discussion before Definition 2.1. -/
def formula : SetTheorySemisentence 1 :=
  “height. ∀ X r, !isNonempty X →
    (∀ α ∈ height, ∀ f, !functionGraph f X α → ∃ x ∈ X, !atDef r f x) →
    ∃ g, !functionGraph g X height ∧ ∀ α ∈ height, ∀ f, !restrict.dfn f g α →
      ∀ x, !atDef g α x → !atDef r f x”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

def HistoryChoiceOn (height X : V) : Prop :=
  ∀ r : V, IsNonempty X →
    (∀ α ∈ height, ∀ f ∈ X ^ α, ∃ x ∈ X, At E r f x) →
    ∃ g ∈ X ^ height, ∀ α ∈ height, ∀ x, At E g α x → At E r (g ↾ α) x

def HistoryChoice (height : V) : Prop := ∀ X : V, HistoryChoiceOn height X

theorem formula_eval (height : V) : formula.Evalb ![height] ↔ HistoryChoice height := by
  simp [formula, HistoryChoice, HistoryChoiceOn, isNonempty, isNonempty_def, Rew.q_subst, functionGraph_defines.iff, restrict.defined.iff,
    at_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private def ExtendsHistory (r a f y : V) : Prop :=
  (∃ β x : V, domain f = SetTheory.succ β ∧ ⟨β, x⟩ₖ ∈ f ∧ ⟨x, y⟩ₖ ∈ r) ∨
  (¬ ∃ β : V, domain f = SetTheory.succ β) ∧ y = a

private theorem restrict_function {g X Y A : V} (function : g ∈ Y ^ X) (included : A ⊆ X) :
    (g ↾ A) ∈ Y ^ A := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨original, x, hx, y, rfl⟩ := mem_restrict_iff.mp hp
    exact mem_prod_iff.mpr ⟨x, hx, y, (mem_of_mem_functions function original).2, rfl⟩
  · intro x hx
    obtain ⟨y, entry, unique⟩ := exists_unique_of_mem_function function x (included x hx)
    exact ⟨y, kpair_mem_restrict_iff.mpr ⟨entry, hx⟩, fun z hz => unique z (kpair_mem_restrict_iff.mp hz).1⟩

/-- A branch for the longer history restricts to one for the shorter
history. The extended rule uses an arbitrary value after the cutoff. -/
theorem HistoryChoiceOn.mono {short long : Ordinal V} {Y : V} (below : short ≤ long)
    (choice : HistoryChoiceOn (long : V) Y) : HistoryChoiceOn (short : V) Y := by
  classical
  intro r populated total
  obtain ⟨seed, inY⟩ := populated.nonempty
  let histories := historySpace (long : V) Y
  let rule (f y : V) := (domain f ∈ (short : V) ∧ At E r f y) ∨
    (domain f ∉ (short : V) ∧ y = seed)
  have defined : ℒₛₑₜ-relation[V] rule := by
    have edges := At_definable (V := V)
    unfold rule
    definability
  let extended := OpenTuring.SetTheory.Graphs.boundedRelationGraph histories Y rule defined
  have edges (g y : V) : At E extended g y ↔ g ∈ histories ∧ y ∈ Y ∧ rule g y :=
    (at_iff_mem_kpair _ _ _).trans OpenTuring.SetTheory.Graphs.boundedRelationGraph_reads
  have follows (α : V) (inside : α ∈ (long : V)) (f : V) (fn : f ∈ Y ^ α) :
      ∃ y ∈ Y, At E extended f y := by
    have prior : f ∈ histories := mem_historySpace.mpr ⟨α, inside, fn⟩
    have length := domain_eq_of_mem_function fn
    by_cases early : α ∈ (short : V)
    · obtain ⟨y, hy, accepted⟩ := total α early f fn
      exact ⟨y, hy, (edges f y).mpr ⟨prior, hy, .inl ⟨length.symm ▸ early, accepted⟩⟩⟩
    · exact ⟨seed, inY, (edges f seed).mpr ⟨prior, inY, .inr ⟨length.symm ▸ early, rfl⟩⟩⟩
  obtain ⟨g, fn, branch⟩ := choice extended populated follows
  refine ⟨g ↾ (short : V), restrict_function fn below, fun α hα x entry => ?_⟩
  have longEnough : α ∈ (long : V) := below α hα
  have original := (kpair_mem_restrict_iff.mp ((at_iff_mem_kpair _ _ _).mp entry)).1
  have accepted := ((edges (g ↾ α) x).mp
    (branch α longEnough x ((at_iff_mem_kpair _ _ _).mpr original))).2.2
  have prefixDomain : domain (g ↾ α) = α :=
    domain_eq_of_mem_function (restrict_function fn (long.ordinal.toIsTransitive.transitive _ longEnough))
  rw [restrict_restrict_of_subset (short.ordinal.toIsTransitive.transitive α hα)]
  exact (accepted.resolve_right fun h => h.1 (prefixDomain.symm ▸ hα)).2

theorem HistoryChoice.mono {short long : Ordinal V} (below : short ≤ long)
    (choice : HistoryChoice (long : V)) : HistoryChoice (short : V) :=
  fun Y => (choice Y).mono below

/-- If the history length contains ω, dependent choice for that length
gives the ordinary pointed form on the model's natural numbers. -/
theorem HistoryChoice.pointed {height : V} [IsOrdinal height] (choice : HistoryChoice height) (naturals : (ω : V) ⊆ height) :
    OpenTuring.SetTheory.Choice.PointedDC V := by
  classical
  intro r X a _ start serial
  let prior := historySpace height X
  obtain ⟨R, spec⟩ := separation_exists (prior ×ˢ X)
    (fun p : V => ∃ f y : V, p = ⟨f, y⟩ₖ ∧ ExtendsHistory r a f y)
    (by unfold ExtendsHistory; definability)
  have edge (f y : V) : At E R f y ↔ f ∈ prior ∧ y ∈ X ∧ ExtendsHistory r a f y := by
    rw [at_iff_mem_kpair, spec]
    constructor
    · rintro ⟨inProduct, old, value, eq, rule⟩
      obtain ⟨same, sameValue⟩ := kpair_inj eq
      subst old
      subst value
      have inBoth : f ∈ prior ∧ y ∈ X := by simpa using inProduct
      exact ⟨inBoth.1, inBoth.2, rule⟩
    · rintro ⟨fIn, yIn, rule⟩
      exact ⟨mem_prod_iff.mpr ⟨f, fIn, y, yIn, rfl⟩, f, y, rfl, rule⟩
  have successorRule (α f : V) (inside : α ∈ height) (function : f ∈ X ^ α) : ∃ y ∈ X, At E R f y := by
    by_cases previous : ∃ β : V, domain f = SetTheory.succ β
    · obtain ⟨β, shape⟩ := previous
      have earlier : β ∈ α := (domain_eq_of_mem_function function) ▸ shape.symm ▸ mem_succ_self β
      obtain ⟨x, xIn, atX⟩ := exists_of_mem_function function β earlier
      obtain ⟨y, yIn, related⟩ := serial x xIn
      exact ⟨y, yIn, (edge f y).mpr ⟨mem_historySpace.mpr ⟨α, inside, function⟩, yIn, .inl ⟨β, x, shape, atX, related⟩⟩⟩
    · exact ⟨a, start, (edge f a).mpr ⟨mem_historySpace.mpr ⟨α, inside, function⟩, start, .inr ⟨previous, rfl⟩⟩⟩
  obtain ⟨g, function, follows⟩ := choice X R ⟨a, start⟩ fun α ha f hf => successorRule α f ha hf
  have historyDomain (α : V) (inside : α ∈ height) : domain (g ↾ α) = α := by
    have sub : α ⊆ height := (show IsOrdinal height from inferInstance).toIsTransitive.transitive α inside
    rw [domain_restrict_eq, domain_eq_of_mem_function function, inter_eq_right_of_subset sub]
  refine ⟨g ↾ (ω : V), restrict_function function naturals, ?_, ?_⟩
  · have zeroIn := naturals 0 zero_mem_ω
    obtain ⟨y, _, hit⟩ := exists_of_mem_function function 0 zeroIn
    have rule := ((edge _ y).mp (follows 0 zeroIn y ((at_iff_mem_kpair g 0 y).mpr hit))).2.2
    have equal : y = a := by
      rcases rule with ⟨β, x, shape, _, _⟩ | ⟨_, equal⟩
      · have impossible : β ∈ (0 : V) := (historyDomain 0 zeroIn) ▸ shape.symm ▸ mem_succ_self β
        rw [zero_def] at impossible
        exact (not_mem_empty impossible).elim
      · exact equal
    exact kpair_mem_restrict_iff.mpr ⟨equal ▸ hit, zero_mem_ω⟩
  · intro n hn x y hx hy
    have next := naturals _ (ω_succ_closed hn)
    have hit := (kpair_mem_restrict_iff.mp hy).1
    have rule := ((edge _ y).mp (follows (SetTheory.succ n) next y ((at_iff_mem_kpair g (SetTheory.succ n) y).mpr hit))).2.2
    rcases rule with ⟨β, value, shape, member, related⟩ | ⟨noPred, _⟩
    · have pred : β = n := succ_inj.mp (shape.symm.trans (historyDomain (SetTheory.succ n) next))
      subst β
      have agree := (exists_unique_of_mem_function function n (naturals n hn)).unique
        (kpair_mem_restrict_iff.mp member).1 (kpair_mem_restrict_iff.mp hx).1
      exact agree ▸ related
    · exact (noPred ⟨n, historyDomain (SetTheory.succ n) next⟩).elim

/-- The intermediate rank theory uses dependent choice at the ordinal
of the rank embedding, a single sentence over ZF. -/
def strengthenedRank : SetTheorySentence :=
  “∃ height D j, !IsOrdinal.dfn height ∧ !formula height ∧
    (∃ a b, !succ.dfn a height ∧ !succ.dfn b a ∧ !cumulativeLevelDef D b) ∧
    !codedElementaryDef D j ∧ ∃ p ∈ D, ¬!ClosedChoice.edgeFormula j p p”

theorem models_strengthened : V↓[ℒₛₑₜ] ⊧ strengthenedRank ↔ ∃ γ : Ordinal V, ∃ j : V,
    HistoryChoice (γ : V) ∧ CodedElementary (cumulativeLevel (γ.succ.succ : V)) j ∧
      (∃ p ∈ cumulativeLevel (γ.succ.succ : V), ¬At E j p p) := by
  have reading : V↓[ℒₛₑₜ] ⊧ strengthenedRank ↔ ∃ height D j : V,
      IsOrdinal height ∧ HistoryChoice height ∧ D = cumulativeLevel (SetTheory.succ (SetTheory.succ height)) ∧
      CodedElementary D j ∧ ∃ p ∈ D, ¬At E j p p := by
    simp [strengthenedRank, models_iff, IsOrdinal.defined.iff, formula_eval, cumulativeLevel_defines.iff,
      succ.defined.iff, codedElementary_defines.iff, ClosedChoice.eval_edge, at_iff_mem_kpair]
  rw [reading]
  constructor
  · rintro ⟨height, D, j, ordinal, choice, rfl, elementary, moved⟩
    exact ⟨ordinal.toOrdinal, j, choice, elementary, moved⟩
  · rintro ⟨γ, j, choice, elementary, moved⟩
    exact ⟨γ, _, j, γ.ordinal, choice, rfl, elementary, moved⟩

theorem rank_of_strengthened (h : V↓[ℒₛₑₜ] ⊧ strengthenedRank) : V↓[ℒₛₑₜ] ⊧ RankStatement.rankEmbeddingSentence := by
  obtain ⟨γ, j, _, elementary, moved⟩ := models_strengthened.mp h
  exact RankStatement.models_iff_embedding.mpr ⟨γ, j, elementary, moved⟩

end OpenTuring.SetTheory.OrdinalChoice
