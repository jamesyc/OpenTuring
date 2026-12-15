module
public import OpenTuring.Theory.NFU.RelationGraph
public import OpenTuring.Theory.NFU.Induction
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Rank

/-! Rank calculus for any homogeneous internally well-founded relation.
The comparison is the least represented predecessor-matching relation, and
every induction predicate below carries an actual stratification witness.
No ordinal-valued rank function or external well-foundedness is assumed. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E R : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)
include model

/-- Any represented homogeneous relation closed under predecessor matching
contains the least comparison. -/
theorem rank_least {Q : V → V → Prop}
    (defined : Definable E (fun _ : Fin 2 => 0) (fun args => Q (args 0) (args 1)))
    (closed : ∀x y, RankRule R Q x y → Q x y) {x y : V}
    (rank : RankLe E R x y) : Q x y := by
  obtain ⟨graph,_,spec⟩ := model.relationGraph_exists defined
  have valid : RankClosed E R graph := by
    intro a b matching
    apply (spec.value model.pairing).mpr
    apply closed a b
    intro c edge
    obtain ⟨d,target,linked⟩ := matching c edge
    exact ⟨d,target,(spec.value model.pairing).mp linked⟩
  exact (spec.value model.pairing).mp (rank graph valid)

variable (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
include model relation

theorem rank_inverse {x y : V} (rank : RankLe E R x y) : RankRule R (RankLe E R) x y := by
  have defined := (Definable.rankLe relation).and
    (Definable.rankRule relation (Definable.rankLe relation))
  have both : RankLe E R x y ∧ RankRule R (RankLe E R) x y :=
    model.rank_least (Q := fun a b => RankLe E R a b ∧ RankRule R (RankLe E R) a b)
      defined (fun a b matching => by
      have ordinary : RankRule R (RankLe E R) a b := by
        intro c edge
        obtain ⟨d,target,first,_⟩ := matching c edge
        exact ⟨d,target,first⟩
      exact ⟨RankLe.grow ordinary,ordinary⟩) rank
  exact both.2

theorem rank_iff {x y : V} : RankLe E R x y ↔ RankRule R (RankLe E R) x y :=
  ⟨model.rank_inverse relation,RankLe.grow⟩

variable (founded : InternallyWellFounded E R)
include founded

theorem rank_refl (x : V) : RankLe E R x x := by
  have defined : Definable E (fun _ : Fin 1 => 0) (fun args => RankLe E R (args 0) (args 0)) :=
    (Definable.rankLe relation).binaryRelation 0 0 rfl
  apply model.wellFounded_induction founded defined ?_ x
  intro a ih
  apply RankLe.grow
  exact fun b edge => ⟨b,edge,ih b edge⟩

theorem rank_trans {x y z : V} (first : RankLe E R x y) (second : RankLe E R y z) :
    RankLe E R x z := by
  have left : Definable E (fun _ : Fin 3 => 0)
      (fun args => RankLe E R (args 2) (args 1)) :=
    (Definable.rankLe relation).binaryRelation 2 1 rfl
  have right : Definable E (fun _ : Fin 3 => 0)
      (fun args => RankLe E R (args 1) (args 0)) :=
    (Definable.rankLe relation).binaryRelation 1 0 rfl
  have result : Definable E (fun _ : Fin 3 => 0)
      (fun args => RankLe E R (args 2) (args 0)) :=
    (Definable.rankLe relation).binaryRelation 2 0 rfl
  have defined := (left.imp (right.imp result)).all_first.all_first
  have all : ∀x y z, RankLe E R x y → RankLe E R y z → RankLe E R x z := by
    apply model.wellFounded_induction founded
      (P := fun x => ∀y z, RankLe E R x y → RankLe E R y z → RankLe E R x z) defined
    intro a ih b c ab bc
    apply RankLe.grow
    intro lower predecessor
    obtain ⟨middle,edgeB,lowerRank⟩ := model.rank_inverse relation ab lower predecessor
    obtain ⟨upper,edgeC,upperRank⟩ := model.rank_inverse relation bc middle edgeB
    exact ⟨upper,edgeC,ih lower predecessor middle upper lowerRank upperRank⟩
  exact all x y z first second

theorem rank_le_of_edge {x y : V} (edge : R x y) : RankLe E R x y := by
  have predecessor : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) := relation
  have rank : Definable E (fun _ : Fin 2 => 0) (fun args => RankLe E R (args 0) (args 1)) :=
    Definable.rankLe relation
  have defined := (predecessor.imp rank).all_first
  have all : ∀y x, R x y → RankLe E R x y := by
    apply model.wellFounded_induction founded
      (P := fun y => ∀x, R x y → RankLe E R x y) defined
    intro a ih b ba
    apply RankLe.grow
    intro c cb
    exact ⟨b,ba,ih b ba c cb⟩
  exact all y x edge

theorem rank_lt_of_edge {x y : V} (edge : R x y) : RankLt E R x y :=
  ⟨x,edge,model.rank_refl relation founded x⟩

theorem rank_le_of_lt {x y : V} (rank : RankLt E R x y) : RankLe E R x y := by
  obtain ⟨a,edge,below⟩ := rank
  exact model.rank_trans relation founded below (model.rank_le_of_edge relation founded edge)

theorem rank_lt_of_le_of_lt {x y z : V} (first : RankLe E R x y) (second : RankLt E R y z) :
    RankLt E R x z := by
  obtain ⟨a,edge,below⟩ := second
  exact ⟨a,edge,model.rank_trans relation founded first below⟩

theorem rank_lt_of_lt_of_le {x y z : V} (first : RankLt E R x y) (second : RankLe E R y z) :
    RankLt E R x z := by
  obtain ⟨a,edge,below⟩ := first
  obtain ⟨b,target,comparison⟩ := model.rank_inverse relation second a edge
  exact ⟨b,target,model.rank_trans relation founded below comparison⟩

theorem rank_lt_irrefl (x : V) : ¬RankLt E R x x := by
  have defined : Definable E (fun _ : Fin 1 => 0) (fun args => ¬RankLt E R (args 0) (args 0)) :=
    ((Definable.rankLt relation).binaryRelation 0 0 rfl).not
  apply model.wellFounded_induction founded defined ?_ x
  intro a ih below
  obtain ⟨b,edge,rank⟩ := below
  exact ih b edge (model.rank_lt_of_lt_of_le relation founded
    (model.rank_lt_of_edge relation founded edge) rank)

/-- The weak/strict comparison dichotomy, proved by internal induction. -/
theorem rank_dichotomy (x y : V) : RankLe E R x y ∨ RankLt E R y x := by
  classical
  have weak : Definable E (fun _ : Fin 2 => 0) (fun args => RankLe E R (args 1) (args 0)) :=
    (Definable.rankLe relation).binaryRelation 1 0 rfl
  have strict : Definable E (fun _ : Fin 2 => 0) (fun args => RankLt E R (args 0) (args 1)) :=
    Definable.rankLt relation
  have defined := (weak.or strict).all_first
  have all : ∀x y, RankLe E R x y ∨ RankLt E R y x := by
    apply model.wellFounded_induction founded
      (P := fun x => ∀y, RankLe E R x y ∨ RankLt E R y x) defined
    intro a ih b
    by_cases below : RankLe E R a b
    · exact .inl below
    · have missing : ∃u, R u a ∧ ¬RankLt E R u b := by
        apply Classical.byContradiction
        intro none
        apply below
        apply RankLe.grow
        intro u edge
        apply Classical.byContradiction
        intro noMatch
        exact none ⟨u,edge,noMatch⟩
      obtain ⟨u,edge,noMatch⟩ := missing
      refine .inr ⟨u,edge,RankLe.grow ?_⟩
      intro w predecessor
      rcases ih u edge w with smaller | larger
      · exact False.elim (noMatch ⟨w,predecessor,smaller⟩)
      · exact larger
  exact all x y

theorem rank_total (x y : V) : RankLe E R x y ∨ RankLe E R y x :=
  (model.rank_dichotomy relation founded x y).elim Or.inl
    (fun strict => .inr (model.rank_le_of_lt relation founded strict))

theorem rank_not_lt_of_le {x y : V} (below : RankLe E R x y) : ¬RankLt E R y x := by
  intro reverse
  exact model.rank_lt_irrefl relation founded x
    (model.rank_lt_of_le_of_lt relation founded below reverse)

end OpenTuring.Theory.NFU.SetModel
