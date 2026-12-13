module
public import I0_387.Source.RankStage
public import Foundation.FirstOrder.SetTheory.FunctionSet

@[expose] public section

namespace I0_387.Source

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (IsLevel)


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

theorem graph_object (d j : V) :
    ∃ g : V, g ⊆ d ×ˢ d ∧ ∀ x y, ⟨x, y⟩ₖ ∈ g ↔ x ∈ d ∧ y ∈ d ∧ graph E d j x y := by
  let P (p : V) := ∃ x y : V, p = ⟨x,y⟩ₖ ∧ graph E d j x y
  have defined : ℒₛₑₜ-predicate P := by
    unfold P graph
    definability
  obtain ⟨g, reads⟩ := separation_exists (d ×ˢ d) P defined
  refine ⟨g, fun p hp => ((reads p).mp hp).1, fun x y => ?_⟩
  rw [reads]
  constructor
  · rintro ⟨bounds, a, b, eq, edge⟩
    obtain ⟨rfl, rfl⟩ := kpair_inj eq
    have xy : x ∈ d ∧ y ∈ d := by simpa using bounds
    exact ⟨xy.1, xy.2, edge⟩
  · rintro ⟨xd, yd, edge⟩
    exact ⟨mem_prod_iff.mpr ⟨x, xd, y, yd, rfl⟩, x, y, rfl, edge⟩

private theorem graph_mono {d f g x y : V} (le : f ⊆ g)
    (edge : graph E d f x y) : graph E d g x y := by
  obtain ⟨t, inside, value⟩ := edge
  exact ⟨t, le _ inside, value⟩

/-- The directed predecessor game gives a function preserving membership
on the represented stage. -/
theorem directedGame_graph {d j k : V} (st : stage E d) (atom : atomic E d k)
    (pred : predecessor E d j k) (totalG : total E d j) (directed : upper E j) :
    ∃ g : V, g ∈ d ^ d ∧
      (∀ x y, ⟨x, y⟩ₖ ∈ g ↔ x ∈ d ∧ y ∈ d ∧ graph E d j x y) ∧
      (∀ x y z w, ⟨x, y⟩ₖ ∈ g → ⟨z, w⟩ₖ ∈ g → (x ∈ z ↔ y ∈ w)) := by
  have trans := stage_transitive st
  obtain ⟨l, lk, atomicL⟩ := atom
  obtain ⟨s, _, covers, plays⟩ := pred l lk
  have together {a b c e : V}
      (first : graph E d j a b) (second : graph E d j c e) :
      ∃ q ∈ s, graph E d q a b ∧ graph E d q c e := by
    obtain ⟨p, pj, first⟩ := first
    obtain ⟨r, rj, second⟩ := second
    obtain ⟨q, qj, pq, rq⟩ := directed p pj r rj
    exact ⟨q, covers q qj, ⟨p, pq, first⟩, ⟨r, rq, second⟩⟩
  have agrees {a b c e : V} (ad : a ∈ d) (bd : b ∈ d) (cd : c ∈ d) (ed : e ∈ d)
      (first : graph E d j a b) (second : graph E d j c e) : a ∈ c ↔ b ∈ e := by
    obtain ⟨q, qs, first, second⟩ := together first second
    obtain ⟨r, rl, qr, _, _⟩ := plays q qs a ad
    exact atomicL r rl a ad b bd c cd e ed (graph_mono qr first) (graph_mono qr second)
  have unique {a b c : V} (ad : a ∈ d) (bd : b ∈ d) (cd : c ∈ d)
      (first : graph E d j a b) (second : graph E d j a c) : b = c := by
    obtain ⟨q, qs, first, second⟩ := together first second
    apply mem_ext_iff.mpr
    intro z
    by_cases zd : z ∈ d
    · obtain ⟨r, rl, qr, ⟨u, ud, incoming⟩, _⟩ := plays q qs z zd
      have zb := atomicL r rl u ud z zd a ad b bd incoming (graph_mono qr first)
      have zc := atomicL r rl u ud z zd a ad c cd incoming (graph_mono qr second)
      exact zb.symm.trans zc
    · exact iff_of_false (fun hz => zd (trans.transitive b bd z hz))
        (fun hz => zd (trans.transitive c cd z hz))
  obtain ⟨g, sub, reads⟩ := graph_object d j
  have fn : g ∈ d ^ d := by
    apply mem_function_iff.mpr
    refine ⟨sub, ?_⟩
    intro x xd
    obtain ⟨y, yd, edge⟩ := totalG x xd
    refine ⟨y, (reads x y).mpr ⟨xd, yd, edge⟩, fun z hz => ?_⟩
    obtain ⟨_, zd, step⟩ := (reads x z).mp hz
    exact unique xd zd yd step edge
  refine ⟨g, fn, reads, ?_⟩
  intro x y z w src dst
  obtain ⟨xd, yd, first⟩ := (reads x y).mp src
  obtain ⟨zd, wd, second⟩ := (reads z w).mp dst
  exact agrees xd yd zd wd first second

theorem rankSpec_graph (h : rankSpec E true) :
    ∃ d g : V, IsLevel d ∧ g ∈ d ^ d ∧
      (∀ x y z w, ⟨x, y⟩ₖ ∈ g → ⟨z, w⟩ₖ ∈ g → (x ∈ z ↔ y ∈ w)) ∧
      ∃ x ∈ d, ⟨x, x⟩ₖ ∉ g ∧ high E d x := by
  obtain ⟨d, j, k, t, st, atom, pred, initial, totalG, directed, movedG⟩ := h
  change t = j at initial
  subst t
  obtain ⟨g, fn, reads, agrees⟩ := directedGame_graph st atom pred totalG directed
  obtain ⟨x, xd, moves, upper⟩ := movedG
  exact ⟨d, g, (stage_iff_cumulativeLevel d).mp st, fn, agrees,
    x, xd, fun fixed => moves ((reads x x).mp fixed).2.2, upper⟩

end I0_387.Source
