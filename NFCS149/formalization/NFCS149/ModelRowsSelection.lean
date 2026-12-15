module

public import NFCS149.ModelRowsStack

/-! Uniform internal positions of every retained row in a generated stack. -/

@[expose] public section
namespace NFCS149.ModelRows

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.CantorStack
open NFCS149.ModelPostfix

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
theorem pack_append (first last : List A) (base : A) :
    pack (first ++ last) base = pack first (pack last base) :=
  packListC_append first last base

theorem select_block (rows : List Calculus.Row) (row : Calculus.Row) (member : row ∈ rows) :
    ∃ before after : Nat, ∀ rank parameter cache base : A, ∃ suffix,
      Extension (ofNatA A before) (pack (rows.map (fun r => value r rank parameter cache)) base)
        (pairC A (value row rank parameter cache) suffix) ∧
      Extension (ofNatA A after) suffix base := by
  obtain ⟨first, last, equal⟩ := List.append_of_mem member
  refine ⟨first.length, last.length, fun rank parameter cache base =>
    ⟨pack (last.map (fun r => value r rank parameter cache)) base, ?_, ?_⟩⟩
  · rw [equal, List.map_append, List.map_cons, pack_append]
    change Extension _ (pack _ (pairC A _ (pack _ base))) _
    simpa only [List.length_map] using pack_extension hPA
      (first.map (fun r => value r rank parameter cache))
      (pairC A (value row rank parameter cache) (pack (last.map (fun r => value r rank parameter cache)) base))
  · simpa only [List.length_map] using
      pack_extension hPA (last.map (fun r => value r rank parameter cache)) base

private theorem highest_selection (row : Calculus.Row) (rank parameter : A)
    (retained : row = .cantorian → ltA A (zeroA A) rank) :
    ∃ before after : A, ∀ cache top stack, ∃ suffix,
      Extension before (output hPA parameter rank cache top stack)
        (pairC A (value row rank parameter cache) suffix) ∧
      Extension after suffix (pairC A top stack) := by
  rcases pa_cases hPA rank with rfl | ⟨rank, rfl⟩
  · have member : row ∈ [.transitivity, .composition, .congruence, .extensional, .tester, .konst] := by
      cases row <;> simp
      exact (pa_not_lt_zero hPA _ (retained rfl)).elim
    obtain ⟨before, after, select⟩ := select_block hPA _ row member
    refine ⟨ofNatA A before, ofNatA A after, fun cache top stack => ?_⟩
    rw [output_zero hPA]
    exact select (zeroA A) parameter cache (pairC A top stack)
  · have member : row ∈ [.cantorian, .transitivity, .composition, .congruence,
        .extensional, .tester, .konst] := by cases row <;> simp
    obtain ⟨before, after, select⟩ := select_block hPA _ row member
    refine ⟨addA A (addA A (mulA A (ofNatA A 7) rank) (ofNatA A 6)) (ofNatA A before),
      ofNatA A after, fun cache top stack => ?_⟩
    obtain ⟨suffix, prefixRun, tailRun⟩ := select (succA A rank) parameter cache (pairC A top stack)
    refine ⟨suffix, ?_, tailRun⟩
    rw [output_successor hPA]
    exact extension_trans hPA (output_extension hPA parameter rank (succA A cache)
      (value .cantorian (succA A rank) parameter cache)
      (pack (six (succA A rank) parameter cache) (pairC A top stack))) prefixRun

/-- The position depends on rank and clock offset, but not on incoming stack
contents. This is the uniformity needed by internally coded proof compilation. -/
theorem select_row (row : Calculus.Row) (rank parameter : A)
    (retained : row = .cantorian → ltA A (zeroA A) rank) (offset : A) :
    ∃ before after : A, ∀ cache top stack, ∃ suffix,
      Extension before (output hPA parameter (addA A rank offset) cache top stack)
        (pairC A (value row rank parameter (addA A cache offset)) suffix) ∧
      Extension after suffix (pairC A top stack) := by
  have defined : Definable1 A (fun offset => ∃ before after, ∀ cache top stack, ∃ suffix,
      Extension before (output hPA parameter (addA A rank offset) cache top stack)
        (pairC A (value row rank parameter (addA A cache offset)) suffix) ∧
      Extension after suffix (pairC A top stack)) := by
    apply FiniteDefinable.ex
    apply FiniteDefinable.ex
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    apply FiniteDefinable.ex
    have out : FiniteDefinableFunction L_arith A (fun xs : Fin 7 → A =>
        output hPA parameter (addA A rank (xs 0)) (xs 3) (xs 4) (xs 5)) :=
      (output_defined hPA).app (gs := ![fun _ => parameter, fun xs => addA A rank (xs 0),
        fun xs => xs 3, fun xs => xs 4, fun xs => xs 5])
        (Fin.cases (.const parameter) (Fin.cases (definable_add.app₂ (.const rank) (.proj 0))
          (Fin.cases (.proj 3) (Fin.cases (.proj 4) (Fin.cases (.proj 5) (fun i => i.elim0))))))
    exact (extension_defined hPA (.proj 1) out ((pa_definableFun2_pairC hPA).app₂
      (value_defined hPA row (.const rank) (.const parameter)
        (definable_add.app₂ (.proj 3) (.proj 0))) (.proj 6))).and
      (extension_defined hPA (.proj 2) (.proj 6)
        ((pa_definableFun2_pairC hPA).app₂ (.proj 4) (.proj 5)))
  refine Definable1.induction hPA defined ?_ ?_ offset
  · simpa only [(basicLaws_of_model hPA).add_zero] using
      highest_selection hPA row rank parameter retained
  · rintro offset ⟨before, after, select⟩
    refine ⟨before, addA A after (ofNatA A 7), fun cache top stack => ?_⟩
    obtain ⟨suffix, prefixRun, tailRun⟩ := select (succA A cache)
      (value .cantorian (succA A (addA A rank offset)) parameter cache)
      (pack (six (succA A (addA A rank offset)) parameter cache) (pairC A top stack))
    refine ⟨suffix, ?_, ?_⟩
    · rw [(basicLaws_of_model hPA).add_succ, output_successor hPA]
      simpa only [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ] using prefixRun
    · exact extension_trans hPA tailRun
        (extension_cons hPA _ (pack_extension hPA
          (six (succA A (addA A rank offset)) parameter cache) (pairC A top stack)))

end NFCS149.ModelRows
