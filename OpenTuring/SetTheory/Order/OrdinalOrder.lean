module
public import OpenTuring.SetTheory.SetModel
public import OpenTuring.SetTheory.Membership.Ordinal

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SquareRepresentation.SquareContext

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder

variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

theorem ordinal_empty : OpenTuring.SetTheory.Membership.Ordinal N.mem N.empty where
  transitive := N.transempty
  members_transitive x hx := (N.empty_mem x hx).elim
  ordered := ⟨fun x hx => (N.empty_mem x hx).elim,
    fun x _ _ hx => (N.empty_mem x hx).elim,
    fun x _ hx => (N.empty_mem x hx).elim,
    fun _ subset ⟨x, hx⟩ => (N.empty_mem x (subset x hx)).elim⟩

theorem initial_segment {a b : V} (ha : OpenTuring.SetTheory.Membership.Ordinal N.mem a) (sub : OpenTuring.SetTheory.Membership.Subset N.mem b a)
    (initial : ∀ x, N.mem x b → ∀ y, N.mem y x → N.mem y b) :
    b = a ∨ N.mem b a := by
  classical
  by_cases same : b = a
  · exact Or.inl same
  · have excluded : OpenTuring.SetTheory.Membership.NonemptySet N.mem (N.difference a b) := by
      apply Classical.byContradiction
      intro no
      apply same
      apply OpenTuring.SetTheory.Membership.Subset.antisymm N.operations.extensional sub
      intro x hx
      exact Classical.byContradiction fun absent =>
        no ⟨x, (N.mem_difference a b x).mpr ⟨hx, absent⟩⟩
    have contained : OpenTuring.SetTheory.Membership.Subset N.mem (N.difference a b) a :=
      fun x hx => ((N.mem_difference a b x).mp hx).1
    obtain ⟨x, hx, smallest⟩ := ha.ordered.least (N.difference a b) contained excluded
    have ha₀ := (N.mem_difference a b x).mp hx
    have first : OpenTuring.SetTheory.Membership.Subset N.mem x b := by
      intro y hy
      apply Classical.byContradiction
      intro missing
      have ya := ha.transitive x ha₀.1 y hy
      rcases smallest y ((N.mem_difference a b y).mpr ⟨ya, missing⟩) with eq | reverse
      · exact ha.ordered.irrefl x ha₀.1 (eq ▸ hy)
      · exact OpenTuring.SetTheory.Membership.WellOrderOn.asymm ha.ordered ya ha₀.1 hy reverse
    have second : OpenTuring.SetTheory.Membership.Subset N.mem b x := by
      intro y hy
      rcases ha.ordered.compare y x (sub y hy) ha₀.1 with less | eq | above
      · exact less
      · exact (ha₀.2 (eq ▸ hy)).elim
      · exact (ha₀.2 (initial y hy x above)).elim
    exact Or.inr ((OpenTuring.SetTheory.Membership.Subset.antisymm N.operations.extensional second first) ▸ ha₀.1)

theorem ordinal_compare {a b : V} (ha : OpenTuring.SetTheory.Membership.Ordinal N.mem a) (hb : OpenTuring.SetTheory.Membership.Ordinal N.mem b) :
    N.mem a b ∨ a = b ∨ N.mem b a := by
  let both := N.inter a b
  have inA : OpenTuring.SetTheory.Membership.Subset N.mem both a := fun x hx => ((N.mem_inter a b x).mp hx).1
  have inB : OpenTuring.SetTheory.Membership.Subset N.mem both b := fun x hx => ((N.mem_inter a b x).mp hx).2
  have initial : OpenTuring.SetTheory.Membership.Transitive N.mem both := N.trans_inter ha.transitive hb.transitive
  rcases N.initial_segment ha inA initial with eqA | contA <;>
    rcases N.initial_segment hb inB initial with eqB | contB
  · exact Or.inr (Or.inl (eqA.symm.trans eqB))
  · exact Or.inl (eqA ▸ contB)
  · exact Or.inr (Or.inr (eqB ▸ contA))
  · exact ((ha.of_mem contA).not_mem_self ((N.mem_inter a b both).mpr ⟨contA, contB⟩)).elim

theorem ordinal_subset_iff {a b : V} (ha : OpenTuring.SetTheory.Membership.Ordinal N.mem a) (hb : OpenTuring.SetTheory.Membership.Ordinal N.mem b) :
    OpenTuring.SetTheory.Membership.Subset N.mem a b ↔ N.mem a b ∨ a = b := by
  constructor
  · intro h
    rcases N.ordinal_compare ha hb with ab | eq | ba
    · exact Or.inl ab
    · exact Or.inr eq
    · exact (hb.not_mem_self (h b ba)).elim
  · rintro (h | rfl)
    · exact hb.transitive a h
    · exact OpenTuring.SetTheory.Membership.Subset.refl (E := N.mem) a

theorem ordinal_succ {a : V} (ha : OpenTuring.SetTheory.Membership.Ordinal N.mem a) : OpenTuring.SetTheory.Membership.Ordinal N.mem (N.succ a) := by
  have cover : ∀ x, N.mem x (N.succ a) → OpenTuring.SetTheory.Membership.Ordinal N.mem x := by
    intro x hx
    rcases (N.mem_succ a x).mp hx with before | rfl
    · exact ha.of_mem before
    · exact ha
  refine ⟨N.trans_succ ha.transitive, fun x hx => (cover x hx).transitive, ?_⟩
  refine ⟨fun x hx => (cover x hx).not_mem_self, ?_,
    fun x y hx hy => N.ordinal_compare (cover x hx) (cover y hy), ?_⟩
  · intro x y z _ _ hz xy yz
    exact (cover z hz).transitive y yz x xy
  · intro b sub nonempty
    classical
    by_cases before : OpenTuring.SetTheory.Membership.NonemptySet N.mem (N.inter b a)
    · have small : OpenTuring.SetTheory.Membership.Subset N.mem (N.inter b a) a := fun x hx => ((N.mem_inter b a x).mp hx).2
      obtain ⟨x, hit, least⟩ := ha.ordered.least _ small before
      have found := (N.mem_inter b a x).mp hit
      refine ⟨x, found.1, fun y hy => ?_⟩
      rcases (N.mem_succ a y).mp (sub y hy) with earlier | rfl
      · exact least y ((N.mem_inter b a y).mpr ⟨hy, earlier⟩)
      · exact Or.inr found.2
    · have all (x : V) (hx : N.mem x b) : x = a :=
        ((N.mem_succ a x).mp (sub x hx)).elim
          (fun h => (before ⟨x, (N.mem_inter b a x).mpr ⟨hx, h⟩⟩).elim) id
      obtain ⟨x, hx⟩ := nonempty
      exact ⟨x, hx, fun y hy => Or.inl ((all x hx).trans (all y hy).symm)⟩

theorem ordinal_of_transitive_members {a : V} (trans : OpenTuring.SetTheory.Membership.Transitive N.mem a)
    (below : ∀ x, N.mem x a → OpenTuring.SetTheory.Membership.Ordinal N.mem x) : OpenTuring.SetTheory.Membership.Ordinal N.mem a := by
  refine ⟨trans, fun x hx => (below x hx).transitive, ?_⟩
  refine ⟨fun x hx => (below x hx).not_mem_self, ?_,
    fun x y hx hy => N.ordinal_compare (below x hx) (below y hy), ?_⟩
  · intro x y z _ _ hz xy yz
    exact (below z hz).transitive y yz x xy
  · rintro b belongs ⟨x, hx⟩
    have hxOrd := below x (belongs x hx)
    have ss := N.ordinal_succ hxOrd
    let bounded := N.inter b (N.succ x)
    have bound : OpenTuring.SetTheory.Membership.Subset N.mem bounded (N.succ x) := fun y hy => ((N.mem_inter _ _ _).mp hy).2
    have inhabited : OpenTuring.SetTheory.Membership.NonemptySet N.mem bounded :=
      ⟨x, (N.mem_inter _ _ _).mpr ⟨hx, (N.mem_succ _ _).mpr (Or.inr rfl)⟩⟩
    obtain ⟨y, hit, least⟩ := ss.ordered.least bounded bound inhabited
    have inBoth := (N.mem_inter _ _ _).mp hit
    refine ⟨y, inBoth.1, fun z hz => ?_⟩
    rcases N.ordinal_compare (below z (belongs z hz)) hxOrd with earlier | eq | later
    · exact least z ((N.mem_inter _ _ _).mpr ⟨hz, (N.mem_succ _ _).mpr (Or.inl earlier)⟩)
    · exact least z ((N.mem_inter _ _ _).mpr ⟨hz, (N.mem_succ _ _).mpr (Or.inr eq)⟩)
    · refine Or.inr ?_
      rcases (N.mem_succ _ _).mp inBoth.2 with belowX | same
      · exact (below z (belongs z hz)).transitive x later y belowX
      · exact same.symm ▸ later

theorem ordinal_union (a : V) (all : ∀ x, N.mem x a → OpenTuring.SetTheory.Membership.Ordinal N.mem x) : OpenTuring.SetTheory.Membership.Ordinal N.mem (N.operations.unionSet.union a) := by
  apply N.ordinal_of_transitive_members (N.trans_union fun x hx => (all x hx).transitive)
  intro x hx
  obtain ⟨b, hb, belongs⟩ := (N.operations.unionSet.mem_union a x).mp hx
  exact (all b hb).of_mem belongs

end OpenTuring.SquareRepresentation.SquareContext
