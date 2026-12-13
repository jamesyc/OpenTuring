module
public import OpenTuring.SetTheory.Membership.Formulas
public import OpenTuring.Logic.RankSemantics

open OpenTuring.Logic.Membership

/-! Agreement of two cumulative hierarchies on an internal ordinal.
Only the definable set of disagreement indices needs a minimal element. -/
@[expose] public section

namespace OpenTuring.SetTheory.Membership

open OpenTuring.Logic.FirstOrder

variable {V : Type u} {E : V → V → Prop}

private def Disagree (E : V → V → Prop) (f g i : V) : Prop :=
  ∃ a b, OpenTuring.SetTheory.Arithmetic.At E f i a ∧ OpenTuring.SetTheory.Arithmetic.At E g i b ∧ a ≠ b

private theorem disagree_pure (f g : V) : PureBinary E (fun i _ => Disagree E f g i) := by
  let body := UncheckedSetFormula.someSet fun a => UncheckedSetFormula.someSet fun b =>
    UncheckedSetFormula.both (UncheckedSetFormula.graphValue 1 3 a)
      (UncheckedSetFormula.both (UncheckedSetFormula.graphValue 0 3 b) (UncheckedSetFormula.neg (UncheckedSetFormula.eq a b)))
  have scope : UncheckedSetFormula.Scoped 4 body := by
    simp (disch := decide) only [body, UncheckedSetFormula.scope_someSet, UncheckedSetFormula.scope_both,
      UncheckedSetFormula.scope_graphValue, UncheckedSetFormula.scope_neg, UncheckedSetFormula.scope_eq, and_self]
  refine ⟨[f, g], body 4, scope, fun s params => (UncheckedSetFormula.eval_levels (default := s 0) body scope).trans ?_⟩
  have hf : s 2 = f := params 0 (by simp)
  have hg : s 3 = g := params 1 (by simp)
  simp (disch := decide) only [body, UncheckedSetFormula.holds_someSet, UncheckedSetFormula.holds_both,
    UncheckedSetFormula.holds_graphValue, UncheckedSetFormula.holds_neg, UncheckedSetFormula.holds_eq,
    OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]
  change (∃ a b, OpenTuring.SetTheory.Arithmetic.At E (s 2) (s 0) a ∧ OpenTuring.SetTheory.Arithmetic.At E (s 3) (s 0) b ∧ a ≠ b) ↔ _
  rw [hf, hg]
  rfl

/-- A stage is supplied by a hierarchy on some transitive domain containing the index. -/
def StageAt (E : V → V → Prop) (i value : V) : Prop :=
  ∃ domain graph, Internal.Transitive E domain ∧ Internal.Hierarchy E graph domain ∧
    E i domain ∧ OpenTuring.SetTheory.Arithmetic.At E graph i value

private theorem graph_index_mem {domain graph i value : V} (hf : OpenTuring.SetTheory.Arithmetic.FunctionOn E graph domain)
    (stage : OpenTuring.SetTheory.Arithmetic.At E graph i value) : E i domain := by
  obtain ⟨pair, inGraph, code⟩ := stage
  obtain ⟨j, other, member, code'⟩ := hf.2 pair inGraph
  exact (Internal.orderedPair_injective code' code).1 ▸ member

/-- Hierarchies on different transitive domains agree at common indices in
a transitive ambient set whose nonempty subsets have minimal elements. -/
theorem hierarchy_agreement_in (ext : Internal.Extensional E) (sep : Separation E (PureBinary E))
    {ambient left right f g : V} (trans : Internal.Transitive E ambient)
    (least : HasMinima E ambient) (leftTrans : Internal.Transitive E left)
    (rightTrans : Internal.Transitive E right)
    (hf : Internal.Hierarchy E f left) (hg : Internal.Hierarchy E g right)
    {i a b : V} (hi : E i ambient) (ha : OpenTuring.SetTheory.Arithmetic.At E f i a) (hb : OpenTuring.SetTheory.Arithmetic.At E g i b) : a = b := by
  classical
  apply Classical.byContradiction
  intro ne
  obtain ⟨bad, bad_iff⟩ := sep _ (disagree_pure f g) ambient ambient
  obtain ⟨k, member, minimal⟩ := least bad (fun j hj => ((bad_iff j).mp hj).1)
    ⟨i, (bad_iff i).mpr ⟨hi, a, b, ha, hb, ne⟩⟩
  obtain ⟨hk, c, d, hc, hd, different⟩ := (bad_iff k).mp member
  have hl := graph_index_mem hf.1 hc
  have hr := graph_index_mem hg.1 hd
  have agree {j v w : V} (hj : E j k) (hv : OpenTuring.SetTheory.Arithmetic.At E f j v) (hw : OpenTuring.SetTheory.Arithmetic.At E g j w) : v = w :=
    Classical.byContradiction fun unequal => minimal j hj ((bad_iff j).mpr ⟨trans k hk j hj, v, w, hv, hw, unequal⟩)
  apply different (ext c d fun x => (hf.2 k hl c hc x).trans (Iff.trans ?_ (hg.2 k hr d hd x).symm))
  constructor
  · rintro ⟨j, hj, v, hv, sub⟩
    obtain ⟨w, hw, _⟩ := hg.1.1 j (rightTrans k hr j hj)
    exact ⟨j, hj, w, hw, agree hj hv hw ▸ sub⟩
  · rintro ⟨j, hj, w, hw, sub⟩
    obtain ⟨v, hv, _⟩ := hf.1.1 j (leftTrans k hl j hj)
    exact ⟨j, hj, v, hv, (agree hj hv hw).symm ▸ sub⟩

theorem hierarchy_agreement (ext : Internal.Extensional E) (sep : Separation E (PureBinary E))
    {domain f g : V} (trans : Internal.Transitive E domain) (least : HasMinima E domain)
    (hf : Internal.Hierarchy E f domain) (hg : Internal.Hierarchy E g domain)
    {i a b : V} (hi : E i domain) (ha : OpenTuring.SetTheory.Arithmetic.At E f i a) (hb : OpenTuring.SetTheory.Arithmetic.At E g i b) : a = b :=
  hierarchy_agreement_in ext sep trans least trans trans hf hg hi ha hb

theorem stageAt_unique (ext : Internal.Extensional E) (sep : Separation E (PureBinary E))
    {ambient i a b : V} (trans : Internal.Transitive E ambient) (least : HasMinima E ambient)
    (hi : E i ambient) (left : StageAt E i a) (right : StageAt E i b) : a = b := by
  obtain ⟨_, _, leftTrans, hf, _, ha⟩ := left
  obtain ⟨_, _, rightTrans, hg, _, hb⟩ := right
  exact hierarchy_agreement_in ext sep trans least leftTrans rightTrans hf hg hi ha hb

/-- In a regular membership structure two ranks at the same height agree. -/
theorem rank_unique (ext : Internal.Extensional E) (sep : Separation E (PureBinary E))
    (regular : ∀ bad, (∃ i, E i bad) → ∃ i, E i bad ∧ ∀ j, E j i → ¬E j bad)
    {height a b : V} (left : Internal.RankLike E height a) (right : Internal.RankLike E height b) :
    a = b := by
  obtain ⟨ord, d, f, hd, hf, ha⟩ := left
  obtain ⟨_, d', g, hd', hg, hb⟩ := right
  cases ext d d' (fun x => (hd x).trans (hd' x).symm)
  have trans : Internal.Transitive E d := by
    intro x hx y hy
    apply (hd y).mpr
    rcases (hd x).mp hx with member | rfl
    · exact Or.inl (ord.1 x member y hy)
    · exact Or.inl hy
  exact hierarchy_agreement ext sep trans (fun bad _ => regular bad) hf hg
    ((hd height).mpr (.inr rfl)) ha hb

end OpenTuring.SetTheory.Membership
