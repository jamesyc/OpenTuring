module
public import OpenTuring.SetTheory.Classes.RecurrentPatternSyntax
public import OpenTuring.SetTheory.Rank.RankCollection

/-! Set-indexed bounds on nonrecurrent patterns. Two applications of ordinary
Replacement collect least ordinal bounds, first over the powerset of one
domain and then over a set of domains. No class-length sequence is chosen. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

theorem tracePattern_subset {b : A} {domain pattern index : V}
    (patternSpec : N.TracePattern b domain pattern index) : Subset N.mem pattern domain :=
  fun x member => ((patternSpec x).mp member).1

theorem tracePattern_exists (b : A) (domain index : V) : ∃pattern, N.TracePattern b domain pattern index := by
  obtain ⟨pattern,spec⟩ := N.separate [] (Definable.atom (S := N.square) b
    (n := 2) (i := 0) (j := 1) (by decide) (by decide)) domain index
  exact ⟨pattern,spec⟩

theorem patternStops_exists {b : A} {domain pattern : V}
    (nonrecurrent : ¬N.RecurrentPattern b domain pattern) :
    ∃bound, N.PatternStops b domain pattern bound := by
  classical
  apply Classical.byContradiction
  intro none
  apply nonrecurrent
  intro bound ordinal
  apply Classical.byContradiction
  intro noOccurrence
  exact none ⟨bound,ordinal,fun index indexOrdinal beyond occurrence =>
    noOccurrence ⟨index,indexOrdinal,beyond,occurrence⟩⟩

theorem leastPatternStop_exists {b : A} {domain pattern : V}
    (nonrecurrent : ¬N.RecurrentPattern b domain pattern) :
    ∃bound, N.LeastPatternStop b domain pattern bound := by
  obtain ⟨bound,stops⟩ := N.patternStops_exists nonrecurrent
  obtain ⟨least,_,property,minimal⟩ := N.least_definable_ordinal [domain] pattern
    (N.patternStops_def b (n := 3) (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide))
    ⟨bound,stops.1,stops⟩
  exact ⟨least,property,minimal⟩

theorem leastPatternStop_unique {b : A} {domain pattern first second : V}
    (left : N.LeastPatternStop b domain pattern first)
    (right : N.LeastPatternStop b domain pattern second) : first = second := by
  rcases N.ordinal_compare left.1.1 right.1.1 with below | same | above
  · exact (right.2 first below left.1).elim
  · exact same
  · exact (left.2 second above right.1).elim

theorem patternBound_exists (b : A) (domain : V) : ∃bound, N.PatternBound b domain bound := by
  obtain ⟨bounds,members⟩ := N.image [domain]
    (N.leastPatternStop_def b (n := 3) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide))
    (fun _ _ _ => N.leastPatternStop_unique) (N.power domain)
  let bound := N.operations.unionSet.union bounds
  have boundOrdinal : Ordinal N.mem bound := N.ordinal_union bounds (fun beta member => by
    obtain ⟨_,_,property⟩ := (members beta).mp member
    exact property.1.1)
  refine ⟨bound,boundOrdinal,?_⟩
  intro pattern index indexOrdinal beyond occurrence
  classical
  apply Classical.byContradiction
  intro nonrecurrent
  obtain ⟨beta,stops⟩ := N.leastPatternStop_exists nonrecurrent
  have betaMember : N.mem beta bounds := (members beta).mpr
    ⟨pattern,(N.mem_power domain pattern).mpr (N.tracePattern_subset occurrence),stops⟩
  have betaBelow : Subset N.mem beta bound := fun x hx =>
    (N.operations.unionSet.mem_union bounds x).mpr ⟨beta,betaMember,hx⟩
  have betaBefore : N.mem beta index := by
    rcases (N.ordinal_subset_iff stops.1.1 boundOrdinal).mp betaBelow with earlier | same
    · exact indexOrdinal.transitive bound beyond beta earlier
    · exact same.symm ▸ beyond
  exact stops.1.2 index indexOrdinal betaBefore occurrence

theorem leastPatternBound_exists (b : A) (domain : V) : ∃bound, N.LeastPatternBound b domain bound := by
  obtain ⟨bound,property⟩ := N.patternBound_exists b domain
  obtain ⟨least,_,good,minimal⟩ := N.least_definable_ordinal [] domain
    (N.patternBound_def b (n := 2) (j := 1) (k := 0) (by decide) (by decide))
    ⟨bound,property.1,property⟩
  exact ⟨least,good,minimal⟩

theorem leastPatternBound_unique {b : A} {domain first second : V}
    (left : N.LeastPatternBound b domain first) (right : N.LeastPatternBound b domain second) :
    first = second := by
  rcases N.ordinal_compare left.1.1 right.1.1 with below | same | above
  · exact (right.2 first below left.1).elim
  · exact same
  · exact (left.2 second above right.1).elim

/-- One internal ordinal simultaneously realizes recurrent patterns on
every member of the supplied internal set of test domains. -/
theorem recurrent_patterns_on_family (b : A) (family : V) :
    ∃index, Ordinal N.mem index ∧ ∀domain, N.mem domain family →
      ∃pattern, N.TracePattern b domain pattern index ∧ N.RecurrentPattern b domain pattern := by
  obtain ⟨bounds,members⟩ := N.image []
    (N.leastPatternBound_def b (n := 2) (j := 0) (k := 1) (by decide) (by decide))
    (fun _ _ _ => N.leastPatternBound_unique) family
  let bound := N.operations.unionSet.union bounds
  have boundOrdinal : Ordinal N.mem bound := N.ordinal_union bounds (fun beta member => by
    obtain ⟨_,_,property⟩ := (members beta).mp member
    exact property.1.1)
  let index := N.succ bound
  have indexOrdinal : Ordinal N.mem index := N.ordinal_succ boundOrdinal
  refine ⟨index,indexOrdinal,?_⟩
  intro domain domainMember
  obtain ⟨beta,property⟩ := N.leastPatternBound_exists b domain
  have betaMember : N.mem beta bounds := (members beta).mpr ⟨domain,domainMember,property⟩
  have betaBelow : Subset N.mem beta bound := fun x hx =>
    (N.operations.unionSet.mem_union bounds x).mpr ⟨beta,betaMember,hx⟩
  have betaBefore : N.mem beta index :=
    (N.mem_succ bound beta).mpr ((N.ordinal_subset_iff property.1.1 boundOrdinal).mp betaBelow)
  obtain ⟨pattern,patternSpec⟩ := N.tracePattern_exists b domain index
  exact ⟨pattern,patternSpec,property.1.2 pattern index indexOrdinal betaBefore patternSpec⟩

end OpenTuring.SquareRepresentation.SquareContext
