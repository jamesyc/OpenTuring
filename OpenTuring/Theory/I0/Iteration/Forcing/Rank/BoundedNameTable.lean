module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularBounds
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.NameLedger

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open RankForcing OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def poolReads (A i W C steps cuts : V) : Prop :=
  ∃ l, RankNameLedger W C (limitPoset steps cuts i) i (succ i) l ∧ A = value l i

private def poolDef : SetTheorySemisentence 6 :=
  “A i W C steps cuts. ∃ Q a l, !limitPosetDef Q steps cuts i ∧ !succ.dfn a i ∧
    !rankNameLedgerDef W C Q i a l ∧ !value.dfn A l i”

private theorem pool_defines : Defined (fun v : Fin 6 → V => poolReads (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) poolDef := by
  have ledger : Defined (fun v : Fin 6 → V => RankNameLedger (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) rankNameLedgerDef := by
    refine .mk fun v => ?_
    have eq : ![v 0,v 1,v 2,v 3,v 4,v 5] = v := by funext k; fin_cases k <;> rfl
    exact eq ▸ rankNameLedger_eval (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  exact .mk fun v => by simp [poolDef,poolReads,limitPoset_defines.iff,succ.defined.iff,ledger.iff,value.defined.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

/-- Use the same ordinal for the prefix and for its name pool. The
uniform ledger is in the ground, so later rank induction can read its
checked image internally in the full model. -/
theorem bounded_name_table (height : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height) (steps cuts : V)
    (bound : ∀ i : Ordinal V, i < height → ∃ δ : Ordinal V,
      i < δ ∧ δ < height ∧ Inaccessible δ.val ∧ limitPoset steps cuts i.val ∈ cumulativeLevel δ.val) :
    ∃ T ∈ cumulativeLevel height.val ^ height.val,
      ∀ i ∈ height.val, value T i = rankNames (limitPoset steps cuts i) i := by
  let W := cumulativeLevel height.val
  let C := ℘ W
  let pred (i A : V) := poolReads A i W C steps cuts
  have defP : ℒₛₑₜ-relation[V] pred := by
    let args : Fin 6 → (Fin 2 → V) → V := ![(fun u => u 1),(fun u => u 0),(fun _ => W),(fun _ => C),
      (fun _ => steps),(fun _ => cuts)]
    have defs (k : Fin 6) : (ℒₛₑₜ).DefinableFunction (args k) := by
      fin_cases k <;> first | exact DefinableFunction.projection 0 | exact DefinableFunction.projection 1 |
        exact DefinableFunction.const _
    exact Definable.substitution pool_defines.to_definable (f := args) defs
  have small (i : Ordinal V) (hi : i < height) (a : Ordinal V) (ai : a ≤ i) :
      rankNames (limitPoset steps cuts i.val) a.val ∈ W := by
    obtain ⟨δ,id,dh,big,smallQ⟩ := bound i hi
    have reg := inaccessible_regular δ big
    have one : (1 : V) ∈ δ.val := big.1.toIsTransitive.transitive _ big.2.1 _ one_mem_ω
    have dc := regular_length_succ_closed δ one reg
    exact cumulativeLevel_mono dh.le _ (rankNames_small δ dc reg smallQ a (lt_of_le_of_lt ai id))
  have qSub (i : Ordinal V) (hi : i < height) : limitPoset steps cuts i.val ⊆ W := by
    obtain ⟨δ,_,dh,_,smallQ⟩ := bound i hi
    exact (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ (cumulativeLevel_mono dh.le _ smallQ)
  have pair : ∀ x ∈ W, ∀ y ∈ W, (⟨x,y⟩ₖ : V) ∈ W := fun _ hx _ hy => pair_at_limit height closed hx hy
  have read (i : Ordinal V) (hi : i < height) (A : V) :
      pred i.val A ↔ A = rankNames (limitPoset steps cuts i.val) i.val := by
    constructor
    · rintro ⟨l,ledger,rfl⟩
      exact rankNameLedger_correct i rfl (OpenTuring.SetTheory.Rank.level_transitive height) (qSub i hi) pair ledger _ i.lt_succ
    · rintro rfl
      obtain ⟨l,ledger⟩ := rankNameLedger_exists W (limitPoset steps cuts i.val) i
        (fun a ha => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _
          (small i hi (i.ordinal.of_mem ha).toOrdinal (le_of_lt (show (i.ordinal.of_mem ha).toOrdinal < i from ha))))
        ((OpenTuring.SetTheory.Rank.level_transitive height).transitive _ (small i hi i le_rfl))
      exact ⟨l,ledger,(rankNameLedger_correct i rfl (OpenTuring.SetTheory.Rank.level_transitive height) (qSub i hi) pair ledger _ i.lt_succ).symm⟩
  obtain ⟨T,fn,entries⟩ := relation_graph_exists height.val W pred defP
    (fun i hi => ⟨_,(read (height.ordinal.of_mem hi).toOrdinal hi _).mpr rfl,fun A h =>
      (read (height.ordinal.of_mem hi).toOrdinal hi A).mp h⟩)
    (fun i hi A ha => ((read (height.ordinal.of_mem hi).toOrdinal hi A).mp ha).symm ▸
      small (height.ordinal.of_mem hi).toOrdinal hi (height.ordinal.of_mem hi).toOrdinal le_rfl)
  letI := IsFunction.of_mem fn
  exact ⟨T,fn,fun i hi => (read (height.ordinal.of_mem hi).toOrdinal hi _).mp
    ((entries i hi _).mp (function_value_entry fn hi))⟩

end OpenTuring.SetTheory.Forcing.Iteration
