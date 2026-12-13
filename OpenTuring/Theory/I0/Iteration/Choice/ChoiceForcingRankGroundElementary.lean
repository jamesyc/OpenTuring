module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGroundCritical

@[expose] public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration.RankGround
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula Elementary)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines cumulativeLevel_defined cumulativeLevel_mono mem_cumulativeLevel)
open OpenTuring.FirstOrder.MembershipFragment
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure

private def slots {n : Nat} : Fin ((n+1)+1) → Fin ((n+2)+1) :=
  Fin.snoc (Fin.cases 0 (fun i : Fin n => i.succ.succ.succ)) (0 : Fin (n+1)).succ.succ

/-- Ask for a witness in the first parameter, evaluating the matrix
in the larger structure named by the second parameter. -/
private def witnessTest {n : Nat} (φ : Formula (n+1)) : Formula (n+2) :=
  .ex ((.mem 0 1 : Formula (n+3)).conjunction (rename φ.restrictTo slots))

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem witnessTest_eval {n : Nat} (φ : Formula (n+1)) (small large : V) (params : Fin n → V) :
    (witnessTest φ).eval (fun x y : V => x ∈ y) (small :> large :> params) ↔
      ∃ y ∈ small, evalIn large φ (Fin.cases y params) := by
  simp only [witnessTest,Formula.eval,Formula.eval_conjunction,rename_eval]
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  have env : Fin.cases (motive := fun _ => V) y (small :> large :> params) ∘ slots = Fin.snoc (Fin.cases y params) large := by
    funext i
    cases i using Fin.lastCases with
    | last => simp only [slots,Function.comp_apply,Fin.snoc_last,Fin.cases_succ,Matrix.cons_val_succ,Matrix.cons_val_zero]
    | cast i =>
      simp only [slots,Function.comp_apply,Fin.snoc_castSucc]
      cases i using Fin.cases <;> rfl
  exact Iff.of_eq (congrArg (φ.restrictTo.eval (fun x y : V => x ∈ y)) env)

private theorem witness_at_definable {n : Nat} (φ : Formula (n+1)) (large s : V) (params : Fin n → V) :
    ℒₛₑₜ-predicate[V] (fun i => (witnessTest φ).eval (fun x y : V => x ∈ y) (cumulativeLevel (znth s i) :> large :> params)) := by
  have expr : Defined (fun v : Fin (n+2) → V => (witnessTest φ).eval (fun x y : V => x ∈ y) v) (toFormula (witnessTest φ)) := .mk (toFormula_eval _)
  let F (i : Fin (n+2)) (e : Fin 1 → V) := (cumulativeLevel (znth s (e 0)) :> large :> params) i
  have defs : ∀ i, (ℒₛₑₜ).DefinableFunction (F i) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      exact DefinableFunction₁.comp (F := cumulativeLevel) (hF := cumulativeLevel_defined)
        (DefinableFunction₂.comp (F := znth) (DefinableFunction.const s) (DefinableFunction.projection 0))
    | succ i =>
      cases i using Fin.cases <;> exact DefinableFunction.const _
  exact Definable.substitution (f := F) expr.to_definable defs

/-- A witness for a fixed formula in the large rank already occurs in
the critical rank. Otherwise the same failure propagates along the
model's own critical sequence by induction on its ω. -/
theorem small_witness {j : V → V} (elementary : OpenTuring.FirstOrder.MembershipFragment.Elementary (fun x y : V => x ∈ y) j)
    (γ κ : Ordinal V) (below : κ < γ) (fixed : ∀ x ∈ cumulativeLevel κ.val, j x = x) (height : j γ.val = γ.val)
    {s : V} (first : znth s 0 = κ.val) (next : ∀ n ∈ (ω : V), j (znth s n) = znth s (succ n))
    (stages : ∀ n ∈ (ω : V), znth s n ∈ γ.val) (cofinal : ∀ a ∈ γ.val, ∃ n ∈ (ω : V), a ∈ znth s n)
    {n : Nat} (φ : Formula (n+1)) (params : Fin n → V)
    (small : ∀ i, params i ∈ cumulativeLevel κ.val)
    (existsWitness : ∃ y ∈ cumulativeLevel γ.val, evalIn (cumulativeLevel γ.val) φ (Fin.cases y params)) :
    ∃ y ∈ cumulativeLevel κ.val, evalIn (cumulativeLevel γ.val) φ (Fin.cases y params) := by
  let D := cumulativeLevel γ.val
  let test := witnessTest φ
  have large : j D = D := (SetTheoryMap.preservesFunction elementary cumulativeLevel_defines ![γ.val]).trans (congrArg cumulativeLevel height)
  by_contra none
  have absent : ∀ n ∈ (ω : V), ¬test.eval (fun x y : V => x ∈ y) (cumulativeLevel (znth s n) :> D :> params) := by
    apply naturalNumber_induction
    · exact (witness_at_definable φ D s params).not
    · rw [first]
      exact fun h => none ((witnessTest_eval φ _ D params).mp h)
    · intro i hi notBefore after
      have mapped : j ∘ (cumulativeLevel (znth s i) :> D :> params) =
          cumulativeLevel (znth s (succ i)) :> D :> params := by
        have level : j (cumulativeLevel (znth s i)) = cumulativeLevel (znth s (succ i)) :=
          (SetTheoryMap.preservesFunction elementary cumulativeLevel_defines ![znth s i]).trans (congrArg cumulativeLevel (next i hi))
        simp only [Matrix.comp_vecCons'',level,large,show j ∘ params = params from funext fun k => fixed _ (small k)]
      exact notBefore ((elementary test _).mpr (mapped.symm ▸ after))
  obtain ⟨y,inRank,works⟩ := existsWitness
  obtain ⟨b,hb,sub⟩ := (mem_cumulativeLevel γ).mp inRank
  obtain ⟨i,hi,smallRank⟩ := cofinal b hb
  let β := (γ.ordinal.of_mem (stages i hi)).toOrdinal
  exact absent i hi ((witnessTest_eval φ _ D params).mpr ⟨y,(mem_cumulativeLevel β).mpr ⟨b,smallRank,sub⟩,works⟩)

def includeRank {κ γ : Ordinal V} (le : κ ≤ γ) (a : Points κ) : Points γ :=
  ⟨a.val,cumulativeLevel_mono le _ a.property⟩

theorem elementary_ranks {j : V → V} (elementary : OpenTuring.FirstOrder.MembershipFragment.Elementary (fun x y : V => x ∈ y) j)
    (γ κ : Ordinal V) (below : κ < γ) (fixed : ∀ x ∈ cumulativeLevel κ.val, j x = x) (height : j γ.val = γ.val)
    {s : V} (first : znth s 0 = κ.val) (next : ∀ n ∈ (ω : V), j (znth s n) = znth s (succ n))
    (stages : ∀ n ∈ (ω : V), znth s n ∈ γ.val) (cofinal : ∀ a ∈ γ.val, ∃ n ∈ (ω : V), a ∈ znth s n)
    {n : Nat} (φ : Formula n) (v : Fin n → Points κ) :
    φ.eval (domainMem (cumulativeLevel κ.val)) v ↔ φ.eval (domainMem (cumulativeLevel γ.val)) (includeRank below.le ∘ v) := by
  induction φ with
  | bot | mem => rfl
  | eq =>
    change _ = _ ↔ (includeRank below.le _) = (includeRank below.le _)
    exact ⟨fun eq => congrArg _ eq,fun eq => Subtype.ext (congrArg (fun p : Points γ => p.val) eq)⟩
  | imp _ _ one two => exact (one v).imp (two v)
  | ex p ih =>
    have witness {y : Points γ} (holds : p.eval (domainMem (cumulativeLevel γ.val)) (Fin.cases y (includeRank below.le ∘ v))) :
        ∃ a : Points κ, p.eval (domainMem (cumulativeLevel γ.val)) (includeRank below.le ∘ Fin.cases a v) := by
      let D := cumulativeLevel γ.val
      have agree (z : Points γ) : evalIn D p (Fin.cases z.val (Subtype.val ∘ v)) ↔
          p.eval (domainMem D) (Fin.cases z (includeRank below.le ∘ v)) := by
        have eq : Subtype.val ∘ Fin.cases (motive := fun _ => Points γ) z (includeRank below.le ∘ v) =
            Fin.cases z.val (Subtype.val ∘ v) := by funext i; cases i using Fin.cases <;> rfl
        rw [← eq]
        exact evalIn_points _ _
      obtain ⟨a,ha,ready⟩ := small_witness elementary γ κ below fixed height first next stages cofinal p
        (Subtype.val ∘ v) (fun i => (v i).property) ⟨y.val,y.property,(agree y).mpr holds⟩
      let low : Points κ := ⟨a,ha⟩
      refine ⟨low,?_⟩
      have eq : includeRank below.le ∘ Fin.cases low v = Fin.cases (motive := fun _ => Points γ) (includeRank below.le low) (includeRank below.le ∘ v) := by
        funext i; cases i using Fin.cases <;> rfl
      exact eq.symm ▸ (agree (includeRank below.le low)).mp ready
    constructor
    · rintro ⟨x,h⟩
      have eq : includeRank below.le ∘ Fin.cases x v = Fin.cases (motive := fun _ => Points γ) (includeRank below.le x) (includeRank below.le ∘ v) := by
        funext i; cases i using Fin.cases <;> rfl
      exact ⟨includeRank below.le x,eq ▸ (ih _).mp h⟩
    · rintro ⟨y,h⟩
      obtain ⟨x,found⟩ := witness h
      exact ⟨x,(ih _).mpr found⟩

theorem rank_models_agree {j : V → V} (elementary : OpenTuring.FirstOrder.MembershipFragment.Elementary (fun x y : V => x ∈ y) j)
    (γ κ : Ordinal V) (below : κ < γ) (fixed : ∀ x ∈ cumulativeLevel κ.val, j x = x) (height : j γ.val = γ.val)
    {s : V} (first : znth s 0 = κ.val) (next : ∀ n ∈ (ω : V), j (znth s n) = znth s (succ n))
    (stages : ∀ n ∈ (ω : V), znth s n ∈ γ.val) (cofinal : ∀ a ∈ γ.val, ∃ n ∈ (ω : V), a ∈ znth s n)
    [Nonempty (Points κ)] [Nonempty (Points γ)] (σ : SetTheorySentence) :
    (Points κ)↓[ℒₛₑₜ] ⊧ σ ↔ (Points γ)↓[ℒₛₑₜ] ⊧ σ := by
  have e := elementary_ranks elementary γ κ below fixed height first next stages cofinal (lower σ id Empty.elim) ![]
  have left := closed_eval (V := Points κ) σ
  have right := closed_eval (V := Points γ) σ
  simp only [OpenTuring.Theory.I0.Iteration.stage_mem,Matrix.empty_eq] at left right e
  exact left.symm.trans (e.trans right)

theorem limit_rank_zf {j : V → V} (elementary : OpenTuring.FirstOrder.MembershipFragment.Elementary (fun x y : V => x ∈ y) j)
    (γ κ : Ordinal V) (below : κ < γ) (fixed : ∀ x ∈ cumulativeLevel κ.val, j x = x) (height : j γ.val = γ.val)
    {s : V} (first : znth s 0 = κ.val) (next : ∀ n ∈ (ω : V), j (znth s n) = znth s (succ n))
    (stages : ∀ n ∈ (ω : V), znth s n ∈ γ.val) (cofinal : ∀ a ∈ γ.val, ∃ n ∈ (ω : V), a ∈ znth s n)
    [Nonempty (Points κ)] [Nonempty (Points γ)] (rise : κ.val ∈ j κ.val) :
    (Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  let base := critical_zf elementary κ rise fixed
  exact ⟨fun σ ax => (rank_models_agree elementary γ κ below fixed height first next stages cofinal σ).mp (base.models_set ax)⟩

end OpenTuring.Theory.I0.Iteration.RankGround
