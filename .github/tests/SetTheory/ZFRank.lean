module
import OpenTuring.SetTheory.Membership.ZFRank

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.SetTheory.Square.SquareAxioms OpenTuring.SetTheory.Square.FromClassModel
  OpenTuring.Calculus.RelationEquations.ClassAlgebra OpenTuring.RelationAlgebra.Representation
  OpenTuring.Theory.I3.NamedModels OpenTuring.Theory.I0.ZF OpenTuring.Theory.I0.ZFC OpenTuring.SetTheory.Membership.ZFC OpenTuring.Logic.SatisfactionSemantics

open OpenTuring.Logic.FirstOrder OpenTuring.SetTheory.Membership

example {V : Type} {E : V → V → Prop} (model : ZFModel E)
    (env : Nat → V) (graph : V) : ∃ stage, AllPowers E graph stage :=
  allPowers_exists (model.operations env) model.pureSchemas.replacement graph

example {V : Type} {E : V → V → Prop} (model : ZFModel E)
    (env : Nat → V) (a b : V) : ∃ p, OpenTuring.SetTheory.Arithmetic.Pair E a b p :=
  let ops := model.operations env
  ⟨ops.pairs.pair a b, ops.pairs.mem_pair a b⟩

example {V : Type} {E : V → V → Prop} (model : ZFModel E)
    (env : Nat → V) (a : V) : ∃ p, ∀ x, E x p ↔ ∃ y, E y a ∧ E x y :=
  let ops := model.operations env
  ⟨ops.unionSet.union a, ops.unionSet.mem_union a⟩

example {V : Type} {E : V → V → Prop} (model : ZFModel E) (source parameter : V) :
    ∃ output, ∀ x, E x output ↔ E x source ∧ x = parameter := by
  have described : PureBinary E (fun x _ => x = parameter) := by
    have bound : Bound (.eq 0 2) 3 := by simp [Bound]
    refine ⟨[parameter], .eq 0 2, bound, ?_⟩
    intro s names
    have slot : s 2 = parameter := names 0 (by simp)
    change (s 0 = s 2) ↔ (s 0 = parameter)
    rw [slot]
  exact model.pureSchemas.separation _ described source source

example {V : Type} {E : V → V → Prop} (model : ZFModel E) {height a b : V}
    (left : Internal.RankLike E height a) (right : Internal.RankLike E height b) : a = b :=
  model.rank_unique left right

-- Ordinary ZF supplies pure Replacement and internal minima for rank existence.
example {V : Type} {E : V → V → Prop} (model : ZFModel E)
    {height : V} (ordinal : Internal.OrdinalLike E height) :
    ∃ stage, Internal.RankLike E height stage :=
  model.rank_exists ordinal
