module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Policy
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Refine
public import OpenTuring.Theory.I0.Iteration.InverseReflection.RootChoice

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.Theory.I0.Iteration
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A row contains the new critical point and the graph on the stage
one degree below the former domain. The new critical point stays above
the preceding old critical point. -/
@[expose] def TailRootRow (W C height orbit lock d old κ β tests c k : V) : Prop :=
  c ∈ κ ∧ β ∈ c ∧ CriticalFactor d c k ∧ value k c = κ ∧ value k (k ↾ W) = old ↾ W ∧
    FactorAction (value k) W C height orbit lock c ∧
    ∀ i ∈ (ω : V), i ∈ lh tests → value k (znth tests i) = value old (znth tests i)

private def rowDef : SetTheorySemisentence 12 :=
  “W C h s F d old top b tests c k. c ∈ top ∧ b ∈ c ∧ !criticalFactorDef d c k ∧ !value.dfn top k c ∧
    (∃ r t, !restrict.dfn r k W ∧ !restrict.dfn t old W ∧ !value.dfn t k r) ∧
    !actionDef k c W C h s F ∧ ∃ N L, !isω N ∧ !lh.dfn L tests ∧
      ∀ i ∈ N, i ∈ L → ∃ x y, !znth.dfn x tests i ∧ !value.dfn y k x ∧ !value.dfn y old x”

private theorem row_defines : Defined (fun v : Fin 12 → V =>
    TailRootRow (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)) rowDef :=
  .mk fun v => by simp [rowDef,TailRootRow,criticalFactor_defines.iff,action_defines.iff,restrict.defined.iff,
    value.defined.iff,ω.defined.iff,lh.defined.iff,znth.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,eq_comm]

/-- Choose a whole compatible tail inside the ground model. Each stage
can use a different reserve, old map, lower bound and prescription.
Backward preimages stay inside any fixed member of all the reserves. -/
theorem choose_reserve_tail {W C height orbit locks stages old cuts bounds tests top X B : V}
    (dc : OpenTuring.SetTheory.Choice.PointedDC V) (bX : B ∈ X)
    (stageBounds : ∀ n ∈ (ω : V), znth stages n ⊆ top ∧ X ∈ znth stages n ∧ znth cuts n ⊆ height)
    (locked : ∀ n ∈ (ω : V), X ∈ znth locks n)
    (cutOrd : ∀ n ∈ (ω : V), IsOrdinal (znth cuts n))
    (cutMono : ∀ n ∈ (ω : V), znth cuts n ⊆ znth cuts (SetTheory.succ n))
    (boundsIn : ∀ n ∈ (ω : V), znth bounds n ∈ znth cuts n)
    (localRoots : ∀ n ∈ (ω : V), ∀ β ∈ znth cuts n, ∀ b ∈ X, ∃ c k,
      TailRootRow W C height orbit (znth locks n) (znth stages n) (znth old n) (znth cuts n) β (znth tests n) c k ∧
      ∃ a ∈ znth stages n, value k a = b) :
    ∃ rows past, znth past 0 = B ∧ ∀ n ∈ (ω : V),
      let r := znth rows n
      TailRootRow W C height orbit (znth locks n) (znth stages n) (znth old n) (znth cuts n) (znth bounds n) (znth tests n) (kpair.π₁ r) (kpair.π₂ r) ∧
      znth past n ∈ X ∧ value (kpair.π₂ r) (znth past (SetTheory.succ n)) = znth past n ∧
      kpair.π₁ r ∈ kpair.π₁ (znth rows (SetTheory.succ n)) := by
  let F := height ×ˢ ℘ (top ×ˢ top)
  let row (n r : V) := TailRootRow W C height orbit (znth locks n) (znth stages n) (znth old n) (znth cuts n)
    (znth bounds n) (znth tests n) (kpair.π₁ r) (kpair.π₂ r)
  have dr : ℒₛₑₜ-relation[V] row := by
    let law : SetTheorySemisentence 12 :=
      “n r W C h s ls ds ks cs bs ts. ∃ l d k c b t a f, !znth.dfn l ls n ∧ !znth.dfn d ds n ∧ !znth.dfn k ks n ∧
        !znth.dfn c cs n ∧ !znth.dfn b bs n ∧ !znth.dfn t ts n ∧ !kpair.π₁.dfn a r ∧ !kpair.π₂.dfn f r ∧ !rowDef W C h s l d k c b t a f”
    let slots : Fin 12 → SetTheorySemiterm V 2 := ![#0,#1,&W,&C,&height,&orbit,&locks,&stages,&old,&cuts,&bounds,&tests]
    refine ⟨(Rew.embSubsts slots) ▹ law,fun v => ?_⟩
    rw [Semiformula.eval_embSubsts]
    have env : Semiterm.val v id ∘ slots = ![v 0,v 1,W,C,height,orbit,locks,stages,old,cuts,bounds,tests] := by funext i; fin_cases i <;> rfl
    rw [env]
    simp [law,row,row_defines.iff,znth.defined.iff,kpair.π₁.defined.iff,kpair.π₂.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  have supply (n : V) (hn : n ∈ (ω : V)) (β : V) (βn : β ∈ znth cuts n)
      (lower : znth bounds n ⊆ β) (b : V) (hb : b ∈ X) :
      ∃ r ∈ F, row n r ∧ β ∈ kpair.π₁ r ∧ ∃ a ∈ X, value (kpair.π₂ r) a = b := by
    obtain ⟨c,k,ok,a,ha,atB⟩ := localRoots n hn β βn b hb
    have boundsAt := stageBounds n hn
    have fact := ok.2.2.1
    have kg : k ⊆ top ×ˢ top := by
      intro x hx
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fact.2.1 x hx)
      exact mem_prod_iff.mpr ⟨u,boundsAt.1 _ hu,v,boundsAt.1 _ hv,rfl⟩
    have xFix := ok.2.2.2.2.2.1.2.2.2.1 X (locked n hn)
    have aX := (factor_comparisons fact.2.1 fact.2.2.1 a ha X boundsAt.2.1).2.mpr (by rwa [atB,xFix])
    have rowAt : row n (⟨c,k⟩ₖ : V) := by
      change TailRootRow W C height orbit (znth locks n) (znth stages n) (znth old n) (znth cuts n)
        (znth bounds n) (znth tests n) (kpair.π₁ (⟨c,k⟩ₖ : V)) (kpair.π₂ (⟨c,k⟩ₖ : V))
      rw [kpair.π₁_kpair,kpair.π₂_kpair]
      have smaller : ((cutOrd n hn).of_mem (boundsIn n hn)).toOrdinal ≤ ((cutOrd n hn).of_mem βn).toOrdinal := lower
      have oldBelow : ((cutOrd n hn).of_mem βn).toOrdinal < fact.1.toOrdinal := ok.2.1
      exact ⟨ok.1,lt_of_le_of_lt smaller oldBelow,ok.2.2⟩
    exact ⟨⟨c,k⟩ₖ,mem_prod_iff.mpr ⟨c,boundsAt.2.2 c ok.1,k,mem_power_iff.mpr kg,rfl⟩,rowAt,
      by simpa only [kpair.π₁_kpair] using ok.2.1,a,aX,by simpa only [kpair.π₂_kpair] using atB⟩
  have start := supply 0 zero_mem_ω (znth bounds 0) (boundsIn 0 zero_mem_ω) (subset_refl _) B bX
  let before (r t : V) := kpair.π₁ r ∈ kpair.π₁ t
  obtain ⟨roots,past,atZero,entries⟩ := choose_backward_roots_ordered (F := F) bX kpair.π₂ kpair.π₂.defined.to_definable row dr
    before (by unfold before; definability) dc
    (by obtain ⟨r,hr,rr,_,a,ha,eq⟩ := start; exact ⟨r,hr,rr,a,ha,eq⟩) (fun n hn r _ rr b hb => by
      let t := SetTheory.succ n
      have ht := ω_succ_closed hn
      have rCut : kpair.π₁ r ∈ znth cuts t := cutMono n hn _ rr.1
      let a := ((cutOrd t ht).of_mem (boundsIn t ht)).toOrdinal
      let c := ((cutOrd t ht).of_mem rCut).toOrdinal
      let β := max a c
      have βt : β.val ∈ znth cuts t := max_lt (show a < (cutOrd t ht).toOrdinal from boundsIn t ht)
        (show c < (cutOrd t ht).toOrdinal from rCut)
      obtain ⟨j,hj,law,rise,x,hx,hit⟩ := supply t ht β.val βt (show a ≤ β from le_max_left a c) b hb
      have up : c < (law.2.2.1.1).toOrdinal := lt_of_le_of_lt (le_max_right _ _) (show β < (law.2.2.1.1).toOrdinal from rise)
      exact ⟨j,hj,law,up,x,hx,hit⟩)
  exact ⟨roots,past,atZero,fun n hn => (entries n hn).2⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
