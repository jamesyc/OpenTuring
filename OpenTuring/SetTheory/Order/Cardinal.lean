module
public import OpenTuring.SetTheory.Order.WellOrdering

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SquareRepresentation

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder

variable {A : Type u} {V : Type v} {M : Algebra A}

namespace Definable

variable {N : SquareContext M V} {n i j : Nat}

theorem injects (hi : i < n) (hj : j < n) :
    N.square.Definable n (fun s => N.Injects (s i) (s j)) := by
  have funInto := functionInto (N := N) (n := n + 1) (i := 0) (j := i + 1) (k := j + 1)
    (by omega) (by omega) (by omega)
  have atX := graphValue (N := N) (n := n + 4) (i := 3) (j := 2) (k := 0)
    (by omega) (by omega) (by omega)
  have atY := graphValue (N := N) (n := n + 4) (i := 3) (j := 1) (k := 0)
    (by omega) (by omega) (by omega)
  have eq := Definable.eq (S := N.square) (n := n + 4) (i := 2) (j := 1) (by omega) (by omega)
  have hInj := all (all (all (atX.implies (atY.implies eq))))
  refine (ex (funInto.and hInj)).congr fun s => ?_
  exact ⟨fun ⟨f, ⟨hf, into⟩, one⟩ => ⟨f, hf, fun x y h =>
      into x (SetRecursion.at_domain hf h) y h, one⟩,
    fun ⟨f, h⟩ => ⟨f, ⟨h.functionOn, fun x hx y atF => h.into x y atF⟩, h.unique⟩⟩

end Definable

namespace SquareContext

variable (N : SquareContext M V)

theorem injects_sub {a b : V} (h : OpenTuring.SetTheory.Membership.Subset N.mem a b) : N.Injects a b := by
  obtain ⟨f, onFunction, values⟩ := N.functionOf [] (Definable.eq (S := N.square)
    (n := 2) (i := 0) (j := 1) (by decide) (by decide)) (fun _ _ _ hy hz => hy.symm.trans hz)
    a (fun x _ => ⟨x, rfl⟩)
  refine ⟨f, onFunction, ?_, ?_⟩
  · intro x y hx
    have ⟨inA, same⟩ := (values x y).mp hx
    have eq : x = y := same
    exact eq ▸ h x inA
  · intro x y z hx hy
    exact ((values x z).mp hx).2.trans (((values y z).mp hy).2).symm

theorem injects_trans {a b c : V} (ab : N.Injects a b) (bc : N.Injects b c) : N.Injects a c := by
  obtain ⟨f, hf⟩ := ab
  obtain ⟨g, hg⟩ := bc
  have definable := Definable.ex (
    (Definable.graphValue (N := N) (n := 5) (i := 3) (j := 1) (k := 0)
      (by decide) (by decide) (by decide)).and
    (Definable.graphValue (N := N) (n := 5) (i := 4) (j := 0) (k := 2)
      (by decide) (by decide) (by decide)))
  let property := fun x z => ∃ y, OpenTuring.SetTheory.Arithmetic.At N.mem f x y ∧ OpenTuring.SetTheory.Arithmetic.At N.mem g y z
  have determinate (x y z : V) (hx : property x y) (hy : property x z) : y = z := by
    obtain ⟨i, fi, gi⟩ := hx
    obtain ⟨j, fj, gj⟩ := hy
    obtain ⟨k, _, only⟩ := hf.functionOn.1 x (SetRecursion.at_domain hf.functionOn fi)
    have same := (only i fi).trans (only j fj).symm
    subst j
    obtain ⟨w, _, alone⟩ := hg.functionOn.1 i (hf.into x i fi)
    exact (alone y gi).trans (alone z gj).symm
  have total (x : V) (hx : N.mem x a) : ∃ z, property x z := by
    obtain ⟨y, fy, _⟩ := hf.functionOn.1 x hx
    obtain ⟨z, gz, _⟩ := hg.functionOn.1 y (hf.into x y fy)
    exact ⟨z, y, fy, gz⟩
  obtain ⟨composition, func, values⟩ := N.functionOf [f,g] definable determinate a total
  refine ⟨composition, func, ?_, ?_⟩
  · intro x y hx
    obtain ⟨_, z, _, gz⟩ := (values x y).mp hx
    exact hg.into z y gz
  · intro x y z hx hy
    obtain ⟨_, i, ix, iz⟩ := (values x z).mp hx
    obtain ⟨_, j, jy, jz⟩ := (values y z).mp hy
    have same := hg.unique i j z iz jz
    cases same
    exact hf.unique x y i ix jy

/-- Mutual embeddability in this context, witnessed by two internal injection graphs. -/
abbrev MutuallyEmbeddable (a b : V) := OpenTuring.SetTheory.Membership.MutuallyEmbeddable N.mem a b

theorem orderType_cardinal {a height : V} {r : V → V → Prop} (wellOrder : OpenTuring.SetTheory.Membership.WellOrderOn N.mem r a)
    (type : N.OrderType r a height) : N.MutuallyEmbeddable a height := by
  obtain ⟨f, hf⟩ := type
  have into (x y : V) (h : OpenTuring.SetTheory.Arithmetic.At N.mem f x y) : N.mem y height := (hf.onto y).mpr ⟨x, h⟩
  have injection (x y z : V) (hx : OpenTuring.SetTheory.Arithmetic.At N.mem f x z) (hy : OpenTuring.SetTheory.Arithmetic.At N.mem f y z) : x = y := by
    have no := (hf.ordinal.of_mem (into x z hx)).not_mem_self
    rcases wellOrder.compare x y (SetRecursion.at_domain hf.functionOn hx)
      (SetRecursion.at_domain hf.functionOn hy) with left | same | right
    · exact (no ((hf.order _ _ _ _ hx hy).mp left)).elim
    · exact same
    · exact (no ((hf.order _ _ _ _ hy hx).mp right)).elim
  obtain ⟨inverse, graph, values⟩ := N.functionOf [f] (Definable.graphValue (N := N)
    (n := 3) (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide))
    (fun x y z hy hz => injection y z x hy hz) height (fun x hx => (hf.onto x).mp hx)
  refine ⟨⟨f, hf.functionOn, into, injection⟩, ⟨inverse, graph, ?_, ?_⟩⟩
  · intro x y atInverse
    exact SetRecursion.at_domain hf.functionOn ((values x y).mp atInverse).2
  · intro x y z hx hy
    have vx := ((values x z).mp hx).2
    have vy := ((values y z).mp hy).2
    obtain ⟨w, _, one⟩ := hf.functionOn.1 z (SetRecursion.at_domain hf.functionOn vx)
    exact (one x vx).trans (one y vy).symm

/-- Least ordinal admitting injections in both directions. Only the two
directions of comparison are needed, so no bijection choice is stored. -/
structure Cardinal (a height : V) : Prop where
  ordinal : OpenTuring.SetTheory.Membership.Ordinal N.mem height
  mutuallyEmbeddable : N.MutuallyEmbeddable a height
  minimal : ∀ x, N.mem x height → ¬N.MutuallyEmbeddable a x

end SquareContext

namespace Definable

variable {N : SquareContext M V} {n i j : Nat}

theorem mutuallyEmbeddable (hi : i < n) (hj : j < n) :
    N.square.Definable n (fun s => N.MutuallyEmbeddable (s i) (s j)) :=
  (injects hi hj).and (injects hj hi)

theorem cardinal (hi : i < n) (hj : j < n) :
    N.square.Definable n (fun s => N.Cardinal (s i) (s j)) := by
  have least := boundedAll hj _ (not (mutuallyEmbeddable (N := N) (n := n + 1) (i := i + 1) (j := 0)
    (by omega) (by omega)))
  refine ((ordinal hj).and ((mutuallyEmbeddable hi hj).and least)).congr fun s => ?_
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun h => ⟨h.ordinal, h.mutuallyEmbeddable, h.minimal⟩⟩

end Definable

namespace SquareContext

variable (N : SquareContext M V)

theorem cardinal_exists_of_wellOrder (a relation : V) (ordered : OpenTuring.SetTheory.Membership.WellOrderOn N.mem (OpenTuring.SetTheory.Arithmetic.At N.mem relation) a) :
    ∃ height, N.Cardinal a height := by
  obtain ⟨o, ht⟩ := N.orderType_exists a relation (Definable.graph_relation (N := N)) ordered
  obtain ⟨_, info⟩ := ht
  have same := N.orderType_cardinal ordered ⟨_, info⟩
  have rep : OpenTuring.SetTheory.Membership.OrdinalRepresentative N.mem a o :=
    ⟨⟨info.ordinal.transitive, info.ordinal.members_transitive⟩, info.ordinal.ordered, same.symm⟩
  obtain ⟨k, hk⟩ := OpenTuring.SetTheory.Membership.initialOrdinal_exists N.pureSchemas.separation rep
  exact ⟨k, ⟨hk.ordinal.1, hk.ordinal.2, hk.ordered⟩, hk.size.symm,
    fun x hx h => hk.minimal x hx h.symm⟩

theorem cardinal_exists (choice : OpenTuring.SetTheory.Membership.ChoiceFunctions N.mem) (a : V) : ∃ height, N.Cardinal a height := by
  obtain ⟨r, order⟩ := N.wellOrdering choice a
  exact N.cardinal_exists_of_wellOrder a r order

theorem cardinal_unique {a x y : V} (hx : N.Cardinal a x) (hy : N.Cardinal a y) : x = y := by
  rcases N.ordinal_compare hx.ordinal hy.ordinal with less | eq | greater
  · exact (hy.minimal x less hx.mutuallyEmbeddable).elim
  · exact eq
  · exact (hx.minimal y greater hy.mutuallyEmbeddable).elim


end SquareContext
namespace SetContextWithChoice

theorem cardinal_exists (N : SetContextWithChoice M V) (a : V) : ∃ height, N.Cardinal a height :=
  N.toSquareContext.cardinal_exists N.choiceSet a

end SetContextWithChoice
end OpenTuring.SquareRepresentation
