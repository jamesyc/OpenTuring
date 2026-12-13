module
public import OpenTuring.Theory.I0.Iteration.Hulls.HullCoreModel

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A missing ordinal would bound all collapsed hull ordinals. Replacing
that bounded image by its unique preimages would bound the common fixed ordinals. -/
theorem Witness.hull_core_contains_ordinals {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) (θ : Ordinal V) :
    CollapsedHullCore X history θ.val := by
  let Point := FixedHullPoint X history
  let Core := Subtype (CollapsedHullCore X history)
  letI := class_zf X
  obtain ⟨f, reads, elementary⟩ := w.hull_core_preserves_formulas closed clock pairs onto states
  have base := w.fixed_hull_contains_base closed clock pairs onto states X (mem_insert.mpr (.inl rfl))
  letI : Nonempty Core := ⟨f (⟨basePoint X, base⟩ : Point)⟩
  letI := w.hull_core_zf closed clock pairs onto states
  have ordered (a : Point) (ha : IsOrdinal a.val.val) : IsOrdinal (f a).val := by
    have read {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (x : M) :
        (lower IsOrdinal.dfn id Empty.elim).eval (· ∈ ·) ![x] ↔ IsOrdinal x := by
      exact (by simpa only [Semiformula.Evalb.eq_1, Function.comp_id, Empty.eq_elim] using
        lower_eval IsOrdinal.dfn id Empty.elim ![x] : _ ↔ IsOrdinal.dfn.Evalb ![x]).trans
        (by simpa only [Matrix.vec_single_eq_const] using IsOrdinal.defined.iff (![x] : Fin 1 → M))
    have iff := elementary (lower IsOrdinal.dfn id Empty.elim) ![a]
    have transfer : (lower IsOrdinal.dfn id Empty.elim).eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) ![a.val] ↔
        (lower IsOrdinal.dfn id Empty.elim).eval (· ∈ ·) ![f a] := by
      simpa only [Matrix.vec_single_eq_const, Function.comp_def] using iff
    have source := (read a.val).mpr ((TransitiveClass.ordinal_iff a.val).mpr ha)
    exact (TransitiveClass.ordinal_iff (f a)).mp ((read (f a)).mp (transfer.mp source))
  have from_graph {p x : V} (edge : HullCoreAt X history p x) :
      ∃ a : Point, a.val.val = p ∧ (f a).val = x := by
    let belongs : FixedHullMember X history p := Collapse.LocalCollapseAt.source edge
    let a : Point := ⟨⟨p, belongs.constructible⟩, belongs⟩
    exact ⟨a, rfl, (w.hull_core_at_unique closed clock pairs onto states belongs).unique (reads a) edge⟩
  by_contra missing
  let image := sep θ.val (CollapsedHullCore X history) (TransitiveClass.defined (P := CollapsedHullCore X history))
  have imageRead {x : V} : x ∈ image ↔ x ∈ θ.val ∧ CollapsedHullCore X history x := mem_sep_iff
  let reverse (x p : V) := HullCoreAt X history p x
  have reverseDef : ℒₛₑₜ-relation[V] reverse := by
    letI := (hullCoreAt_defines (V := V)).to_definable
    exact DefinableRel₄.comp (P := HullCoreAt) (DefinableFunction.const X) (DefinableFunction.const history)
      (DefinableFunction.projection 1) (DefinableFunction.projection 0)
  have unique (x : V) (inside : x ∈ image) : ∃! p, reverse x p := by
    obtain ⟨p, edge⟩ := (imageRead.mp inside).2
    refine ⟨p, edge, fun q other => ?_⟩
    obtain ⟨a, ha, fa⟩ := from_graph edge
    obtain ⟨b, hb, fb⟩ := from_graph other
    have same : b = a := f.injective (Subtype.ext (fb.trans fa.symm))
    exact hb.symm.trans ((congrArg (fun z : Point => z.val.val) same).trans ha)
  obtain ⟨preimages, preimageRead⟩ := replacement_rel_exists_of_mem_existsUnique image reverse unique reverseDef
  let ordinals := sep preimages IsOrdinal IsOrdinal.defined.to_definable
  have ordRead {p : V} : p ∈ ordinals ↔ p ∈ preimages ∧ IsOrdinal p := mem_sep_iff
  let bound := (IsOrdinal.sUnion (fun p (hp : p ∈ ordinals) => (ordRead.mp hp).2)).toOrdinal
  obtain ⟨β, above, fixed⟩ := w.common_fixed_ordinals_of_clock closed clock states bound
  have support : CommonFixedPoint X history β.val := ⟨OpenTuring.SetTheory.Classes.ordinal_in_class X β, fixed⟩
  have member := w.fixed_hull_contains_parameters closed clock pairs onto states support β.val (mem_insert.mpr (.inl rfl))
  let a : Point := ⟨⟨β.val, support.1⟩, member⟩
  have target : (f a).val ∈ θ.val := by
    let y := (ordered a β.ordinal).toOrdinal
    apply lt_of_not_ge (a := y) (b := θ)
    intro ble
    rcases eq_or_lt_of_le ble with eq | lt
    · exact missing (congrArg Ordinal.val eq ▸ (f a).property)
    · exact missing (TransitiveClass.mem (f a).property (show θ.val ∈ y.val from lt))
  have preimage := (preimageRead β.val).mpr ⟨(f a).val, imageRead.mpr ⟨target, (f a).property⟩, reads a⟩
  exact (not_lt_of_ge (show β ≤ bound from subset_sUnion_of_mem (ordRead.mpr ⟨preimage, β.ordinal⟩))) above

end OpenTuring.Theory.I0.Iteration
