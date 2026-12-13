module
public import OpenTuring.Theory.Berkeley.AxiomSemantics
public import OpenTuring.SetTheory.Graphs.ModelEmbedding
public import OpenTuring.SetTheory.Graphs.ModelRankGraph

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Theory.Berkeley

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder OpenTuring.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun x y : V => x ∈ y)

/-- Movement with internally elementary restrictions to fixed transitive
members of the chosen domain. -/
def HasRestrictableMovingSet (w : V) : Prop :=
  ∃ a : V, ∀ D : V, IsTransitive D → a ∈ D →
    ∃ j : V, RestrictableEmbedding w D j ∧ ∃ x ∈ a, ¬ OpenTuring.SetTheory.Arithmetic.At E j x x


/-- Each transitive set containing the bound admits a critical point below it. -/
def CriticalBelow (w bound : V) : Prop :=
  ∀ M : V, IsTransitive M → bound ∈ M →
    ∃ j k, k ∈ bound ∧ RestrictableEmbedding w M j ∧ IsCriticalPoint E j k

theorem HasRestrictableMovingSet.ordinal_bound {w : V} (movement : HasRestrictableMovingSet w) :
    ∃ bound : Ordinal V, CriticalBelow w bound.val := by
  classical
  obtain ⟨a, moves⟩ := movement
  obtain ⟨bound, atRank⟩ := Hulls.hierarchy_covers a
  refine ⟨bound, fun M transM boundM => ?_⟩
  obtain ⟨D, transD, mIn, graphIn, aIn, keeps⟩ :=
    parameterEnvelope_three M (hierarchyGraph bound.val) a
  obtain ⟨j, emb, x, xIn, xMoves⟩ := moves D transD aIn
  obtain ⟨fixedM, fixedGraph, _⟩ := keeps emb.embedding
  have movedOrdinal : ∃ k ∈ bound.val, ¬ OpenTuring.SetTheory.Arithmetic.At E j k k := by
    by_contra noneMoved
    have fixes (i : V) (inside : i ∈ bound.val) : OpenTuring.SetTheory.Arithmetic.At E j i i :=
      Classical.byContradiction (fun no => noneMoved ⟨i,inside,no⟩)
    obtain ⟨level, below, included⟩ := (Hulls.mem_hierarchy_iff bound a).mp atRank
    exact xMoves (emb.embedding.fixes_below_hierarchy transD bound.ordinal
      graphIn fixedGraph fixes level below x (included x xIn))
  let moved (k : V) : Prop := k ∈ bound.val ∧ ⟨k,k⟩ₖ ∉ j
  have definableMoved : ℒₛₑₜ-predicate moved := by unfold moved; definability
  have movedSome : ∃ k : Ordinal V, moved k.val := by
    obtain ⟨k, earlier, notFixed⟩ := movedOrdinal
    letI := bound.ordinal
    exact ⟨(IsOrdinal.of_mem earlier).toOrdinal,earlier,
      fun h => notFixed ((Arithmetic.at_iff j k k).mpr h)⟩
  obtain ⟨k, hk, least⟩ := exists_minimal moved definableMoved movedSome
  obtain ⟨smaller, restricted, reads⟩ := emb.restrict transD mIn transM fixedM
  have kM := transM.transitive _ boundM _ hk.1
  have kD := transD.transitive _ mIn _ kM
  refine ⟨smaller, k.val, hk.1, restricted, ?_, ?_⟩
  · intro i hi
    have iM := transM.transitive _ kM _ hi
    have iBound := bound.ordinal.transitive k.val hk.1 i hi
    have fixed : OpenTuring.SetTheory.Arithmetic.At E j i i := by
      by_contra h
      letI := k.ordinal
      let iOrd := (IsOrdinal.of_mem hi).toOrdinal
      have iMoves : moved iOrd.val := ⟨iBound,fun value => h ((Arithmetic.at_iff j i i).mpr value)⟩
      exact not_lt_of_ge (least iOrd iMoves) (show iOrd < k from hi)
    exact (reads i i).mpr ⟨iM,iM,fixed⟩
  · obtain ⟨image, atSmall, _⟩ := restricted.embedding.maps.1.1 k.val kM
    refine ⟨image, atSmall, fun eq => hk.2 ?_⟩
    exact (Arithmetic.at_iff j k.val k.val).mp ((reads _ _).mp (eq.symm ▸ atSmall)).2.2


open UncheckedSetFormula in
def embeddingAt (w D j : Nat) : UncheckedSetFormula :=
  allOf [omegaSet w, functionInto j D D, internallyElementaryOn w D j]

open UncheckedSetFormula in
def restrictionAt (w D j : Nat) : UncheckedSetFormula :=
  both (embeddingAt w D j)
    (every fun M => implies (allOf [mem M D, transitive M, graphValue j M M])
      (someSet fun h => both (embeddingAt w M h)
        (every fun x => every fun y => iff (graphValue h x y)
          (allOf [mem x M, mem y M, graphValue j x y]))))

open UncheckedSetFormula in
def criticalBelowAt (w d : Nat) : UncheckedSetFormula :=
  every fun M => implies (both (transitive M) (mem d M))
    (someSet fun j => someIn d fun k => both (restrictionAt w M j) (criticalPoint j k))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem transitive_semantics (x : V) :
    Internal.Transitive E x ↔ IsTransitive x :=
  ⟨fun h => ⟨h⟩,fun h => h.transitive⟩

section Semantics

open UncheckedSetFormula
variable {n : Nat} {env : Nat → V} {default : V}

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem holds_embeddingAt {w D j : Nat} (hw : w < n) (hD : D < n) (hj : j < n) :
    holds E (embeddingAt w D j) n env default ↔ CodedSelfEmbedding (env w) (env D) (env j) := by
  simp (disch := omega) only [embeddingAt, allOf, holds_both, holds_omegaSet, holds_functionInto,
    holds_internallyElementaryOn, holds_neg, holds_falsity, not_false_eq_true, and_true]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.omega,h.maps,h.elementary⟩⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem holds_restrictionAt {w D j : Nat} (hw : w < n) (hD : D < n) (hj : j < n) :
    holds E (restrictionAt w D j) n env default ↔ RestrictableEmbedding (env w) (env D) (env j) := by
  simp (disch := omega) only [restrictionAt, holds_both, holds_embeddingAt, holds_every,
    holds_implies, allOf, holds_mem, holds_transitive, holds_graphValue, holds_someSet,
    holds_iff, holds_neg, holds_falsity, not_false_eq_true, and_true, OpenTuring.Store.get_set,
    OpenTuring.Store.get_set_other, transitive_semantics, and_imp]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun h => ⟨h.embedding,h.restricts⟩⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem holds_criticalBelowAt {w d : Nat} (hw : w < n) (hd : d < n) :
    holds E (criticalBelowAt w d) n env default ↔ CriticalBelow (env w) (env d) := by
  simp (disch := omega) only [criticalBelowAt, CriticalBelow, holds_every, holds_implies,
    holds_both, holds_transitive, holds_mem, holds_someSet, holds_someIn, holds_restrictionAt,
    holds_criticalPoint, transitive_semantics, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other, and_imp]
end Semantics

open UncheckedSetFormula in
set_option maxHeartbeats 1000000 in
omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem criticalBelow_definable (w : V) : ℒₛₑₜ-predicate (CriticalBelow w) := by
  let p := criticalBelowAt 0 1
  let s : Nat → V := fun _ => w
  let R := OpenTuring.SetTheory.Representation.NDSemantics.sourceRelation (p 2) s
  have described : ℒₛₑₜ-relation R :=
    OpenTuring.SetTheory.Representation.NDSemantics.relation_definable (p 2) s
  have exactR (d : V) : R d w ↔ CriticalBelow w d := by
    let env : Nat → V := fun i => if i = 0 then w else d
    have exactRhs := holds_criticalBelowAt (V := V) (n := 2) (env := env) (default := w)
      (w := 0) (d := 1) (by decide) (by decide)
    have eq : assignment 2 env w = pushValue (pushValue s w) d := by
      funext i
      rcases i with _ | _ | i <;> simp [assignment,pushValue,env,s]
    change eval E (p 2) (assignment 2 env w) ↔ CriticalBelow w d at exactRhs
    rw [eq] at exactRhs
    exact exactRhs
  obtain ⟨formula,meaning⟩ := described
  let terms : Fin 2 → Semiterm ℒₛₑₜ V 1 := ![#0, &w]
  refine ⟨formula ⇜ terms, fun v => ?_⟩
  rw [Semiformula.eval_substs]
  have args : (Semiterm.val (L := ℒₛₑₜ) v id ∘ terms) = ![v 0,w] := by
    funext i
    have two : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases two i with rfl | rfl <;> rfl
  rw [args]
  exact (meaning ![v 0,w]).trans (exactR (v 0))

end OpenTuring.Theory.Berkeley
