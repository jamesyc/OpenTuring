module
public import OpenTuring.SetTheory.Membership.Hierarchy
public import OpenTuring.SetTheory.Membership.RankStep

open OpenTuring.Logic.Membership

/-! Construction of the cumulative hierarchy on an internally well-founded ordinal.
Replacement collects the already determined values below a stage. Separation is
used only for pure membership predicates, including the least missing stage. -/
@[expose] public section

namespace OpenTuring.SetTheory.Membership

open OpenTuring.Logic.FirstOrder
open UncheckedSetFormula

variable {V : Type u} {E : V → V → Prop}

private def stageFormula (i value : Nat) : UncheckedSetFormula :=
  someSet fun dom => someSet fun graph =>
    both (transitive dom) (both (hierarchy graph dom) (both (mem i dom) (graphValue graph i value)))

private theorem stage_scope {n i v : Nat} (hi : i < n) (hv : v < n) :
    Scoped n (stageFormula i v) := by
  simp (disch := omega) only [stageFormula, scope_someSet, scope_both, scope_transitive,
    scope_hierarchy, scope_mem, scope_graphValue, and_self]

private theorem stage_holds {n i v : Nat} {s : Nat → V} {pt : V} (hi : i < n) (hv : v < n) :
    holds E (stageFormula i v) n s pt ↔ StageAt E (s i) (s v) := by
  simp (disch := omega) only [stageFormula, holds_someSet, holds_both, holds_transitive,
    holds_hierarchy, holds_mem, holds_graphValue, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other, StageAt]

private theorem missingStage_pure : PureBinary E (fun i _ => ¬∃ v, StageAt E i v) := by
  let body := neg (someSet fun v => stageFormula 1 v)
  have scope : Scoped 2 body := by
    simp (disch := decide) only [body, scope_neg, scope_someSet, stage_scope]
  refine PureBinary.of_formula (body 2) scope fun s =>
    (eval_levels (default := s 0) body scope).trans ?_
  simp (disch := decide) only [body, holds_neg, holds_someSet, stage_holds, OpenTuring.Store.get_set_other, OpenTuring.Store.get_set]

private theorem entry_pure (ambient : V) :
    PureBinary E (fun i p => E i ambient ∧ ∃ v, StageAt E i v ∧ OpenTuring.SetTheory.Arithmetic.OrderedPair E i v p) := by
  let body := both (mem 2 0) (someSet fun v => both (stageFormula 2 v) (orderedPair 2 v 1))
  have scope : Scoped 3 body := by
    simp (disch := decide) only [body, scope_both, scope_mem, scope_someSet, stage_scope,
      scope_orderedPair, and_self]
  refine ⟨[ambient], body 3, scope, fun s params => (eval_levels (default := s 0) body scope).trans ?_⟩
  have parameter : s 2 = ambient := params 0 (by simp)
  simp (disch := decide) only [body, holds_both, holds_mem, holds_someSet, stage_holds,
    holds_orderedPair, OpenTuring.Store.get_set_other, OpenTuring.Store.get_set]
  change (_ ∧ ∃ v, StageAt E (s 0) v ∧ OpenTuring.SetTheory.Arithmetic.OrderedPair E (s 0) v (s 1)) ↔ _
  rw [← parameter]

/-- Adjoin a single element using Pairing and Union. -/
private theorem insert_exists (ops : Operations E) (set value : V) :
    ∃ out, ∀ x, E x out ↔ E x set ∨ x = value := by
  let singleton := ops.pairs.pair value value
  let bothSets := ops.pairs.pair set singleton
  refine ⟨ops.unionSet.union bothSets, fun x => (ops.unionSet.mem_union bothSets x).trans ?_⟩
  simp only [bothSets, singleton, ops.pairs.mem_pair]
  constructor
  · rintro ⟨s, rfl | rfl, hx⟩
    · exact Or.inl hx
    · exact Or.inr (((ops.pairs.mem_pair value value x).mp hx).elim id id)
  · rintro (hx | rfl)
    · exact ⟨set, Or.inl rfl, hx⟩
    · exact ⟨ops.pairs.pair x x, Or.inr rfl, (ops.pairs.mem_pair x x x).mpr (Or.inl rfl)⟩

private theorem collect (ops : Operations E) (schemas : Schemas E (PureBinary E))
    {ambient dom : V} (trans : Internal.Transitive E ambient) (least : HasMinima E ambient)
    (sub : Subset E dom ambient) (existsAt : ∀ i, E i dom → ∃ v, StageAt E i v) :
    ∃ f, OpenTuring.SetTheory.Arithmetic.FunctionOn E f dom ∧
      ∀ i v, OpenTuring.SetTheory.Arithmetic.At E f i v ↔ E i dom ∧ StageAt E i v := by
  obtain ⟨f, members⟩ := schemas.replacement _ (entry_pure ambient) (by
    rintro i p q ⟨hi, v, hv, hp⟩ ⟨_, w, hw, hq⟩
    obtain rfl : v = w := stageAt_unique ops.extensional schemas.separation trans least hi hv hw
    exact Internal.orderedPair_unique ops.extensional hp hq) dom
  have entry (i v : V) : OpenTuring.SetTheory.Arithmetic.At E f i v ↔ E i dom ∧ StageAt E i v := by
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨j, hj, _, w, hw, q⟩ := (members p).mp hp
      obtain ⟨rfl, rfl⟩ := Internal.orderedPair_injective pair q
      exact ⟨hj, hw⟩
    · rintro ⟨hi, hv⟩
      obtain ⟨p, hp⟩ := Internal.orderedPair_exists ops.pairs i v
      exact ⟨p, (members p).mpr ⟨i, hi, sub i hi, v, hv, hp⟩, hp⟩
  refine ⟨f, ⟨?_, ?_⟩, entry⟩
  · intro i hi
    obtain ⟨v, hv⟩ := existsAt i hi
    exact ⟨v, (entry i v).mpr ⟨hi, hv⟩, fun w hw =>
      stageAt_unique ops.extensional schemas.separation trans least (sub i hi) ((entry i w).mp hw).2 hv⟩
  · intro p hp
    obtain ⟨i, hi, _, v, _, pair⟩ := (members p).mp hp
    exact ⟨i, v, hi, pair⟩

private theorem collected_hierarchy (ops : Operations E) (sep : Separation E (PureBinary E))
    {ambient dom f : V} (trans : Internal.Transitive E ambient) (least : HasMinima E ambient)
    (sub : Subset E dom ambient) (closed : Internal.Transitive E dom)
    (function : OpenTuring.SetTheory.Arithmetic.FunctionOn E f dom)
    (entry : ∀ i v, OpenTuring.SetTheory.Arithmetic.At E f i v ↔ E i dom ∧ StageAt E i v) :
    Internal.Hierarchy E f dom := by
  refine ⟨function, fun i hi v hv x => ?_⟩
  obtain ⟨d, g, td, hg, hid, hat⟩ := ((entry i v).mp hv).2
  apply (hg.2 i hid v hat x).trans
  constructor
  · rintro ⟨j, hji, w, hw, hx⟩
    exact ⟨j, hji, w, (entry j w).mpr ⟨closed i hi j hji, d, g, td, hg, td i hid j hji, hw⟩, hx⟩
  · rintro ⟨j, hji, w, hw, hx⟩
    obtain ⟨u, hu, _⟩ := hg.1.1 j (td i hid j hji)
    have eq : w = u := stageAt_unique ops.extensional sep trans least (sub j (closed i hi j hji))
      ((entry j w).mp hw).2 ⟨d, g, td, hg, td i hid j hji, hu⟩
    exact ⟨j, hji, u, hu, eq ▸ hx⟩

private theorem at_insert {f out p i v : V} (insert : ∀ x, E x out ↔ E x f ∨ x = p)
    (pair : OpenTuring.SetTheory.Arithmetic.OrderedPair E i v p) (j w : V) :
    OpenTuring.SetTheory.Arithmetic.At E out j w ↔ OpenTuring.SetTheory.Arithmetic.At E f j w ∨ j = i ∧ w = v := by
  constructor
  · rintro ⟨q, hq, h⟩
    rcases (insert q).mp hq with hq | rfl
    · exact Or.inl ⟨q, hq, h⟩
    · exact Or.inr (Internal.orderedPair_injective h pair)
  · rintro (⟨q, hq, h⟩ | ⟨rfl, rfl⟩)
    · exact ⟨q, (insert q).mpr (.inl hq), h⟩
    · exact ⟨p, (insert p).mpr (.inr rfl), pair⟩

private theorem extend_stage (ops : Operations E) (schemas : Schemas E (PureBinary E))
    {ambient i : V} (trans : Internal.Transitive E ambient) (least : HasMinima E ambient)
    (hi : E i ambient) (closed : Internal.Transitive E i) (irr : ¬ E i i)
    (earlier : ∀ j, E j i → ∃ v, StageAt E j v) : ∃ v, StageAt E i v := by
  obtain ⟨f, hf, entries⟩ := collect ops schemas trans least (trans i hi) earlier
  have hierarchy := collected_hierarchy ops schemas.separation trans least (trans i hi) closed hf entries
  obtain ⟨v, update⟩ := allPowers_exists ops schemas.replacement f
  obtain ⟨p, pair⟩ := Internal.orderedPair_exists ops.pairs i v
  obtain ⟨g, insert⟩ := insert_exists ops f p
  obtain ⟨d, succ⟩ := insert_exists ops i i
  have read := at_insert insert pair
  have old {j : V} (hj : E j i) (w : V) : OpenTuring.SetTheory.Arithmetic.At E g j w ↔ OpenTuring.SetTheory.Arithmetic.At E f j w := by
    simpa [show j ≠ i from fun e => irr (e ▸ hj)] using read j w
  have atTop (w : V) : OpenTuring.SetTheory.Arithmetic.At E g i w ↔ w = v := by
    simpa [entries, irr] using read i w
  have td : Internal.Transitive E d := by
    intro j hj k hk
    apply (succ k).mpr
    exact Or.inl (((succ j).mp hj).elim (fun h => closed j h k hk) (fun e => e ▸ hk))
  refine ⟨v, d, g, td, ⟨⟨?_, ?_⟩, ?_⟩, (succ i).mpr (.inr rfl), (atTop v).mpr rfl⟩
  · intro j hj
    rcases (succ j).mp hj with earlier | rfl
    · obtain ⟨w, hw, uniq⟩ := hf.1 j earlier
      exact ⟨w, (old earlier w).mpr hw, fun z hz => uniq z ((old earlier z).mp hz)⟩
    · exact ⟨v, (atTop v).mpr rfl, fun z => (atTop z).mp⟩
  · intro q hq
    rcases (insert q).mp hq with hq | rfl
    · obtain ⟨j, w, hj, h⟩ := hf.2 q hq
      exact ⟨j, w, (succ j).mpr (.inl hj), h⟩
    · exact ⟨i, v, (succ i).mpr (.inr rfl), pair⟩
  · intro j hj w hw x
    rcases (succ j).mp hj with earlier | rfl
    · apply (hierarchy.2 j earlier w ((old earlier w).mp hw) x).trans
      exact exists_congr fun k => and_congr_right fun hk => exists_congr fun z =>
        and_congr_left fun _ => (old (closed j earlier k hk) z).symm
    · obtain rfl := (atTop w).mp hw
      apply (update x).trans
      constructor
      · rintro ⟨j, u, hu, hx⟩
        have hj := ((entries j u).mp hu).1
        exact ⟨j, hj, u, (old hj u).mpr hu, hx⟩
      · rintro ⟨j, hj, u, hu, hx⟩
        exact ⟨j, u, (old hj u).mp hu, hx⟩

/-- Construct the hierarchy on an ordinal domain by collecting its uniquely
determined earlier values. The minimum condition ranges over internal subsets. -/
theorem hierarchy_exists (ops : Operations E) (schemas : Schemas E (PureBinary E)) {d : V}
    (ord : Internal.OrdinalLike E d) (least : HasMinima E d) :
    ∃ f, Internal.Hierarchy E f d := by
  classical
  have allStages (i : V) (hi : E i d) : ∃ v, StageAt E i v := by
    apply Classical.byContradiction
    intro absent
    obtain ⟨bad, members⟩ := schemas.separation _ missingStage_pure d d
    obtain ⟨k, hk, minimal⟩ := least bad (fun j hj => ((members j).mp hj).1)
      ⟨i, (members i).mpr ⟨hi, absent⟩⟩
    obtain ⟨hk', missing⟩ := (members k).mp hk
    exact missing (extend_stage ops schemas ord.1 least hk' (ord.2 k hk')
      (fun h => minimal k h hk) (fun j hj => by
        apply Classical.byContradiction
        intro noStage
        exact minimal j hj ((members j).mpr ⟨ord.1 k hk' j hj, noStage⟩)))
  obtain ⟨f, hf, entries⟩ := collect ops schemas ord.1 least (fun _ h => h) allStages
  exact ⟨f, collected_hierarchy ops schemas.separation ord.1 least (fun _ h => h) ord.1 hf entries⟩

theorem rank_exists_of_successor (ops : Operations E) (schemas : Schemas E (PureBinary E))
    {height d : V} (ord : Internal.OrdinalLike E height) (succ : OpenTuring.SetTheory.Arithmetic.Succ E height d)
    (least : HasMinima E d) : ∃ stage, Internal.RankLike E height stage := by
  have ordD : Internal.OrdinalLike E d := by
    constructor
    · intro i hi j hj
      apply (succ j).mpr
      exact Or.inl (((succ i).mp hi).elim (fun h => ord.1 i h j hj) (fun e => e ▸ hj))
    · intro i hi
      exact ((succ i).mp hi).elim (ord.2 i) (fun e => e ▸ ord.1)
  obtain ⟨f, hf⟩ := hierarchy_exists ops schemas ordD least
  obtain ⟨v, hv, _⟩ := hf.1.1 height ((succ height).mpr (.inr rfl))
  exact ⟨v, ord, d, f, succ, hf, hv⟩

/-- Rank existence when the chosen height has an internally well-founded successor. -/
theorem rank_exists (ops : Operations E) (schemas : Schemas E (PureBinary E))
    {height : V} (ord : Internal.OrdinalLike E height)
    (least : ∀ d, OpenTuring.SetTheory.Arithmetic.Succ E height d → HasMinima E d) :
    ∃ stage, Internal.RankLike E height stage := by
  obtain ⟨d, succ⟩ := insert_exists ops height height
  exact rank_exists_of_successor ops schemas ord succ (least d succ)

end OpenTuring.SetTheory.Membership
