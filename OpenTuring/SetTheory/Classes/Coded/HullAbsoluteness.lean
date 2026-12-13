module
public import OpenTuring.SetTheory.Classes.Coded.DefinableHull

public section

open OpenTuring.SetTheory.Classes (class_mem)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X : V}
variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X

theorem class_hull_query {S word i args x : Point} (formed : IsFormulaWord word) :
    QueryDetermines S word i args x ↔ QueryDetermines S.val word.val i.val args.val x.val := by
  constructor
  · intro query y hy
    let p : Point := ⟨y, class_mem S.property hy⟩
    have reads := query p hy
    simpa only [class_satisfies_iff formed, class_seqCons_val, Subtype.ext_iff, p] using reads
  · intro query y hy
    have reads := query y.val hy
    simpa only [class_satisfies_iff formed, class_seqCons_val, Subtype.ext_iff] using reads

private theorem class_hull_arity (w i args : Point) :
    nodeArity w i = SetTheory.succ (lh args) ↔ nodeArity w.val i.val = SetTheory.succ (lh args.val) := by
  simp only [Subtype.ext_iff, nodeArity, class_pi1_val, class_znth_val, TransitiveClass.succ_val, class_lh_val]

/-- The canonical hull computed in the constructible model contains
exactly the elements selected by ambient queries with its parameters. -/
theorem definableHull_val (D S : Point) : (definableHull D S).val = definableHull D.val S.val := by
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hit
    let y : Point := ⟨x, class_mem (definableHull D S).property hit⟩
    obtain ⟨inside, w, wf, i, hi, args, params, arity, reads⟩ := mem_definableHull.mp
      (show y ∈ definableHull D S from hit)
    have index : i.val ∈ lh w.val := class_lh_val w ▸ (show i.val ∈ (lh w).val from hi)
    exact mem_definableHull.mpr ⟨inside, w.val, (class_formula_word_iff w).mp wf, i.val, index,
      args.val, (class_tuple_iff D args).mp params, (class_hull_arity w i args).mp arity, (class_hull_query wf).mp reads⟩
  · intro hit
    obtain ⟨inside, word, formed, i, hi, args, params, arity, reads⟩ := mem_definableHull.mp hit
    let height := Ordinal.ω (V := V)
    have closed : OpenTuring.SetTheory.Rank.SuccClosed height := fun _ smaller => ω_succ_closed smaller
    obtain ⟨w, _, wf, length, arities, numeric, truth⟩ :=
      formula_word_in_carrier height closed (OpenTuring.SetTheory.Rank.ordinal_subset_level height) formed
    let u : Point := ⟨w, numeric_word_in_class wf numeric⟩
    have insideWord : i ∈ (lh u).val := (class_lh_val u).symm ▸ length.symm ▸ hi
    let index : Point := ⟨i, class_mem (lh u).property insideWord⟩
    let labels : Point := ⟨args, tuple_in_class D params⟩
    let y : Point := ⟨x, class_mem S.property inside⟩
    have inner : IsFormulaWord u := (class_formula_word_iff u).mpr wf
    have query : QueryDetermines S.val u.val index.val labels.val y.val := fun z hz =>
      (truth S.val i _).trans (reads z hz)
    have proof : y ∈ definableHull D S := mem_definableHull.mpr
      ⟨inside, u, inner, index, insideWord, labels, (class_tuple_iff D labels).mpr params,
        (class_hull_arity u index labels).mpr ((arities i hi).trans arity), (class_hull_query inner).mpr query⟩
    exact proof

end OpenTuring.SetTheory.RelativeHierarchy
