module
public import OpenTuring.Theory.NFU.GraphClosure
public import OpenTuring.Theory.NFU.RankLifting

/-! Rank initiality follows from the stable-transitive fixedness theorem.
That intermediate theorem is kept explicit here so its Cantorian proof can
be composed without importing it into the rank-calculus construction. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

/-- Stable transitive collections suffice for the full rank-initiality
argument, via the represented transitive closure and the mixed-type lift. -/
theorem graphRank_initial_of_stableFixed
    (stableFixed : ∀source, (∀x, E x source → model.IsGraphType x) → model.GraphStable source →
      model.GraphTransitive source → ∀x, E x source → model.GraphFixed x)
    {x y : V} (fixedX : model.GraphFixed x) (typeY : model.IsGraphType y)
    (below : model.GraphRankLe y x) : model.GraphFixed y := by
  have closureFixed : ∀v, E v (model.graphClosure x) → model.GraphFixed v :=
    stableFixed _ (model.graphClosure_contained fixedX.1) (model.graphClosure_stable fixedX)
      (model.graphClosure_transitive x)
  have lift : model.GraphRankLift x :=
    model.graphRankLift_on_fixed_collection closureFixed (model.graphClosure_transitive x)
      x (model.graphClosure_contains x)
  have defined : Definable E (fun _ : Fin 1 => 0)
      (fun args => model.IsGraphType (args 0) ∧ model.GraphRankLe (args 0) x) :=
    (model.isGraphType_defined _ 0).and
      ((model.graphRankLe_defined (types := fun _ : Fin 2 => 0) 1 0 rfl).fix_first x)
  obtain ⟨lower,_,spec⟩ := model.set_exists
    (P := fun z => model.IsGraphType z ∧ model.GraphRankLe z x) defined
  have contained : ∀z, E z lower → model.IsGraphType z := fun z hz => ((spec z).mp hz).1
  have stable : model.GraphStable lower := by
    intro z
    constructor
    · intro member
      obtain ⟨typeZ,rank⟩ := (spec z).mp member
      have raisedRank : model.GraphRankLe z (model.graphRaise x) := fixedX.2.symm ▸ rank
      obtain ⟨original,typeOriginal,originalRank,same⟩ := lift z typeZ raisedRank
      exact ⟨original,(spec original).mpr ⟨typeOriginal,originalRank⟩,same⟩
    · rintro ⟨original,member,rfl⟩
      have raisedRank := model.graphRank_raise ((spec original).mp member).2
      rw [fixedX.2] at raisedRank
      exact (spec _).mpr ⟨model.graphRaise_isGraphType original,raisedRank⟩
  have transitive : model.GraphTransitive lower := by
    intro a member b edge
    exact (spec b).mpr ⟨model.graphMembership_source edge,
      model.graphRank_trans (model.graphRank_le_of_member edge) ((spec a).mp member).2⟩
  exact stableFixed lower contained stable transitive y ((spec y).mpr ⟨typeY,below⟩)

def GraphRankInitial (source : V) : Prop :=
  ∀x, E x source → ∀y, model.IsGraphType y → model.GraphRankLe y x → E y source

theorem graphRankInitial_transitive {source : V} (initial : model.GraphRankInitial source) :
    model.GraphTransitive source :=
  fun x hx y edge => initial x hx y (model.graphMembership_source edge) (model.graphRank_le_of_member edge)

/-- A represented rank-initial collection contains every fixed type exactly
when it fails to be stable. -/
theorem graph_initial_stability
    (stableFixed : ∀source, (∀x, E x source → model.IsGraphType x) → model.GraphStable source →
      model.GraphTransitive source → ∀x, E x source → model.GraphFixed x)
    {source : V} (contained : ∀x, E x source → model.IsGraphType x)
    (initial : model.GraphRankInitial source) :
    (∀x, model.GraphFixed x → E x source) ↔ ¬model.GraphStable source := by
  classical
  constructor
  · intro all stable
    have membersFixed := stableFixed source contained stable (model.graphRankInitial_transitive initial)
    apply model.graph_fixed_not_represented
    exact ⟨source,fun x => ⟨membersFixed x,all x⟩⟩
  · intro notStable x fixedX
    have missing : ∃a, E a source ∧ ¬model.GraphFixed a := by
      apply Classical.byContradiction
      intro none
      apply notStable
      apply model.graphStable_of_fixed
      intro a member
      exact Classical.byContradiction (fun no => none ⟨a,member,no⟩)
    obtain ⟨a,member,notFixed⟩ := missing
    rcases model.graphRank_total x a with lower | upper
    · exact initial a member x fixedX.1 lower
    · exact False.elim (notFixed
        (model.graphRank_initial_of_stableFixed stableFixed fixedX (contained a member) upper))

end OpenTuring.Theory.NFU.SetModel
