module
public import OpenTuring.SetTheory.Coding.CodedElementarity
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Rank.SuccessorClosure

public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair At_definable)
open OpenTuring.SetTheory.Graphs (functionGraphOver functionGraphOver_apply functionGraphOver_function value_of_entry)
open OpenTuring.SetTheory.Choice (compose_onto)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (a b : V) => a ∈ b)

@[expose] def CodesOrder (X r α : V) : Prop :=
  IsOrdinal α ∧ ∃ f ∈ α ^ X, range f = α ∧
    ∀ (x y a b : V), At E f x a → At E f y b → ((⟨x, y⟩ₖ : V) ∈ r ↔ a ∈ b)

private theorem codesOrder_definable (X : V) : ℒₛₑₜ-relation[V] (CodesOrder X) := by
  have edges := At_definable (V := V)
  unfold CodesOrder
  definability

/-- The comparison relation induced on the carrier determines the
ordinal of any surjective enumeration. -/
theorem codesOrder_unique {X r α β : V} (atA : CodesOrder X r α) (atB : CodesOrder X r β) :
    α = β := by
  obtain ⟨aOrdinal, f, fn, fRange, fOrder⟩ := atA
  obtain ⟨bOrdinal, g, gn, gRange, gOrder⟩ := atB
  have compare {x y a b c d : V} (fa : At E f x a) (fb : At E f y b)
      (ga : At E g x c) (gb : At E g y d) : a ∈ b ↔ c ∈ d :=
    (fOrder x y a b fa fb).symm.trans (gOrder x y c d ga gb)
  have chart (a : V) (inside : a ∈ α) : ∃ x ∈ X, At E f x a := by
    obtain ⟨x, edge⟩ := mem_range_iff.mp (fRange.symm ▸ inside)
    exact ⟨x, (mem_of_mem_functions fn edge).1, (at_iff_mem_kpair f x a).mpr edge⟩
  have other (b : V) (inside : b ∈ β) : ∃ x ∈ X, At E g x b := by
    obtain ⟨x, edge⟩ := mem_range_iff.mp (gRange.symm ▸ inside)
    exact ⟨x, (mem_of_mem_functions gn edge).1, (at_iff_mem_kpair g x b).mpr edge⟩
  let agrees (a : V) := ∀ x b : V, At E f x a → At E g x b → a = b
  have defined : ℒₛₑₜ-predicate[V] agrees := by
    have edges := At_definable (V := V)
    unfold agrees
    definability
  have all : ∀ a : Ordinal V, agrees a.val := by
    apply transfinite_induction agrees defined
    intro a earlier x b fa gb
    apply mem_ext_iff.mpr
    intro z
    have aIn : a.val ∈ α := (mem_of_mem_functions fn ((at_iff_mem_kpair f x a).mp fa)).2
    have bIn : b ∈ β := (mem_of_mem_functions gn ((at_iff_mem_kpair g x b).mp gb)).2
    constructor
    · intro below
      have zIn := aOrdinal.toIsTransitive.transitive _ aIn _ below
      obtain ⟨y, hy, fz⟩ := chart z zIn
      obtain ⟨c, _, gc⟩ := exists_of_mem_function gn y hy
      have edge := (at_iff_mem_kpair g y c).mpr gc
      have same : z = c := earlier (IsOrdinal.of_mem below).toOrdinal below y c fz edge
      exact same.symm ▸ (compare fz fa edge gb).mp below
    · intro below
      have zIn := bOrdinal.toIsTransitive.transitive _ bIn _ below
      obtain ⟨y, hy, gz⟩ := other z zIn
      obtain ⟨c, _, fc⟩ := exists_of_mem_function fn y hy
      have edge := (at_iff_mem_kpair f y c).mpr fc
      have smaller := (compare edge fa gz gb).mpr below
      have same := earlier (IsOrdinal.of_mem smaller).toOrdinal smaller y z edge gz
      exact same ▸ smaller
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, fz⟩ := chart z hz
    obtain ⟨y, hy, gy⟩ := exists_of_mem_function gn x hx
    have same : z = y := all ((aOrdinal.of_mem hz).toOrdinal) x y fz ((at_iff_mem_kpair g x y).mpr gy)
    exact same.symm ▸ hy
  · intro hz
    obtain ⟨x, hx, gz⟩ := other z hz
    obtain ⟨y, hy, fy⟩ := exists_of_mem_function fn x hx
    exact (all ((aOrdinal.of_mem hy).toOrdinal) x z ((at_iff_mem_kpair f x y).mpr fy) gz) ▸ hy

private theorem chart_codes_order {X α f : V} (ordinal : IsOrdinal α) (function : f ∈ α ^ X)
    (onto : range f = α) : ∃ r ∈ ℘ (X ×ˢ X), CodesOrder X r α := by
  let comparison (p : V) := ∃ x y a b : V, p = ⟨x, y⟩ₖ ∧ At E f x a ∧ At E f y b ∧ a ∈ b
  letI := IsFunction.of_mem function
  let r := sep (X ×ˢ X) comparison (by
    have edges := At_definable (V := V)
    unfold comparison
    definability)
  refine ⟨r, mem_power_iff.mpr (fun _ h => (mem_sep_iff.mp h).1), ordinal, f, function, onto, ?_⟩
  intro x y a b left right
  constructor
  · intro inR
    obtain ⟨_, u, v, c, d, eq, first, second, before⟩ := mem_sep_iff.mp inR
    obtain ⟨rfl, rfl⟩ := kpair_inj eq
    have isA : c = a := IsFunction.unique ((at_iff_mem_kpair f x c).mp first) ((at_iff_mem_kpair f x a).mp left)
    have isB : d = b := IsFunction.unique ((at_iff_mem_kpair f y d).mp second) ((at_iff_mem_kpair f y b).mp right)
    exact isA ▸ isB ▸ before
  · intro before
    have hx := (mem_of_mem_functions function ((at_iff_mem_kpair f x a).mp left)).1
    have hy := (mem_of_mem_functions function ((at_iff_mem_kpair f y b).mp right)).1
    exact mem_sep_iff.mpr ⟨mem_prod_iff.mpr ⟨x, hx, y, hy, rfl⟩, x, y, a, b, rfl, left, right, before⟩

/-- The reachable ordinals include zero, with no surjection required
for the empty ordinal. -/
@[expose] def CarrierOrdinal (X α : V) : Prop :=
  α = ∅ ∨ ∃ f ∈ α ^ X, range f = α

def carrierOrdinalDef : SetTheorySemisentence 2 :=
  “X α. !isEmpty α ∨ ∃ f, !OpenTuring.SetTheory.Graphs.functionGraph f α X ∧ !range.dfn α f”

theorem carrierOrdinal_defines :
    Defined (fun v : Fin 2 → V => CarrierOrdinal (v 0) (v 1)) carrierOrdinalDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  exact .mk fun v => by simp [carrierOrdinalDef, CarrierOrdinal, empty.iff, OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,
    range.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const, eq_comm]

theorem carrierOrdinal_definable : ℒₛₑₜ-relation[V] (CarrierOrdinal : V → V → Prop) := by
  exact carrierOrdinal_defines.to_definable

/-- Collecting the ordinals represented by the comparison relations
on the carrier gives a bound, without a choice of enumerations. -/
private theorem carrierOrdinals_bounded (X : V) : ∃ α : Ordinal V, ¬CarrierOrdinal X α.val := by
  let codes := sep (℘ (X ×ˢ X)) (fun r => ∃ α, CodesOrder X r α) (by
    have codes := codesOrder_definable X
    definability)
  have hasCode (r : V) (hr : r ∈ codes) : ∃! α, CodesOrder X r α := by
    obtain ⟨_, α, hα⟩ := mem_sep_iff.mp hr
    exact ⟨α, hα, fun β hβ => codesOrder_unique hβ hα⟩
  obtain ⟨ordinals, collected⟩ :=
    replacement_rel_exists_of_mem_existsUnique codes (CodesOrder X) hasCode (codesOrder_definable X)
  have all (α : V) (inside : α ∈ ordinals) : IsOrdinal α := by
    obtain ⟨_, _, spec⟩ := (collected α).mp inside
    exact spec.1
  let α := (IsOrdinal.sUnion all).toOrdinal.succ
  have excluded : (α : V) ∉ ordinals := fun inside =>
    mem_irrefl (⋃ˢ ordinals) ((subset_sUnion_of_mem inside) _ (mem_succ_self _))
  refine ⟨α, fun reached => ?_⟩
  rcases reached with zero | ⟨f, fn, onto⟩
  · have present : ⋃ˢ ordinals ∈ (α : V) := mem_succ_self _
    exact not_mem_empty (zero ▸ present)
  · obtain ⟨r, hr, codesA⟩ := chart_codes_order α.ordinal fn onto
    exact excluded ((collected _).mpr ⟨r, mem_sep_iff.mpr ⟨hr, _, codesA⟩, codesA⟩)

@[expose] def CarrierTheta (X α : V) : Prop :=
  IsOrdinal α ∧ ¬CarrierOrdinal X α ∧ ∀ β ∈ α, CarrierOrdinal X β

def carrierThetaDef : SetTheorySemisentence 2 :=
  “X α. !IsOrdinal.dfn α ∧ ¬!carrierOrdinalDef X α ∧ ∀ β ∈ α, !carrierOrdinalDef X β”

theorem carrierTheta_defines : Defined (fun v : Fin 2 → V => CarrierTheta (v 0) (v 1)) carrierThetaDef :=
  .mk fun v => by simp [carrierThetaDef, CarrierTheta, IsOrdinal.defined.iff,
    carrierOrdinal_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- The least ordinal outside the carrier's surjective reach exists
in every model of ZF. -/
theorem carrierTheta_exists_unique (X : V) : ∃! α, CarrierTheta X α := by
  letI := carrierOrdinal_definable (V := V)
  have defined : ℒₛₑₜ-predicate[V] (fun α => ¬CarrierOrdinal X α) :=
    (DefinableRel.comp (P := CarrierOrdinal) (DefinableFunction.const X) (DefinableFunction.projection 0)).not
  obtain ⟨α, missing, least⟩ := exists_minimal (fun a => ¬CarrierOrdinal X a) defined (carrierOrdinals_bounded X)
  have below (β : V) (inside : β ∈ (α : V)) : CarrierOrdinal X β := by
    by_contra absent
    have before : (IsOrdinal.of_mem inside).toOrdinal < α := inside
    exact (not_le_of_gt before) (least _ absent)
  refine ⟨α, ⟨α.ordinal, missing, below⟩, fun β spec => ?_⟩
  have upper : α ≤ spec.1.toOrdinal := least spec.1.toOrdinal spec.2.1
  have lower : spec.1.toOrdinal ≤ α := le_of_not_gt fun lt => missing (spec.2.2 α lt)
  exact congrArg Ordinal.val (le_antisymm lower upper)

/-- Every ordinal included in a carrier-enumerable set is below Θ. -/
theorem carrierTheta_bounds_surjection {X θ T f : V} (least : CarrierTheta X θ)
    (α : Ordinal V) (inside : α.val ⊆ T) (function : f ∈ T ^ X) (onto : range f = T) :
    α.val ∈ θ := by
  by_contra outside
  let bound := least.1.toOrdinal
  have before : bound ≤ α := le_of_not_gt (show ¬α < bound from outside)
  have inhabited : IsNonempty θ := ne_empty_iff_isNonempty.mp fun e => least.2.1 (.inl e)
  obtain ⟨q, qFn, qOnto⟩ := OpenTuring.SetTheory.Choice.subset_retraction (subset_trans before inside) inhabited
  exact least.2.1 (.inr ⟨compose f q, compose_function function qFn, compose_onto qFn onto qOnto⟩)

private theorem carrierOrdinal_successor {X α f square a b : V}
    (origin : a ∈ X) (other : b ∈ X) (different : b ≠ a)
    (paired : square ∈ (X ×ˢ X) ^ X) (pairOnto : range square = X ×ˢ X)
    (function : f ∈ α ^ X) (onto : range f = α) : CarrierOrdinal X (SetTheory.succ α) := by
  classical
  let out (p : V) := if kpair.π₂ p = a then value f (kpair.π₁ p) else α
  have defined : ℒₛₑₜ-function₁[V] out := by
    let R (y p : V) := (kpair.π₂ p = a ∧ y = value f (kpair.π₁ p)) ∨ (kpair.π₂ p ≠ a ∧ y = α)
    have relation : ℒₛₑₜ-relation[V] R := by unfold R; definability
    exact relation.of_iff fun v => by
      by_cases h : kpair.π₂ (v 1) = a <;> simp [out, R, h]
  let g := functionGraphOver (X ×ˢ X) out defined
  have atA (x : V) : out (⟨x, a⟩ₖ : V) = value f x := by simp [out]
  have atB (x : V) : out (⟨x, b⟩ₖ : V) = α := by simp [out, different]
  letI := IsFunction.of_mem function
  have bounded (p : V) (inside : p ∈ X ×ˢ X) : out p ∈ SetTheory.succ α := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp inside
    by_cases same : y = a
    · subst y
      rw [atA]
      obtain ⟨z, hz, edge⟩ := exists_of_mem_function function x hx
      rw [value_of_entry edge]
      exact mem_succ_iff.mpr (.inr hz)
    · simpa [out, same] using mem_succ_self α
  have gfn : g ∈ SetTheory.succ α ^ (X ×ˢ X) := functionGraphOver_function _ _ out defined bounded
  have gOnto : range g = SetTheory.succ α := by
    apply mem_ext_iff.mpr
    intro z
    constructor
    · intro seen
      obtain ⟨p, edge⟩ := mem_range_iff.mp seen
      exact (mem_of_mem_functions gfn edge).2
    · intro seen
      rcases mem_succ_iff.mp seen with same | before
      · subst z
        exact mem_range_of_kpair_mem ((functionGraphOver_apply _ out defined (⟨a, b⟩ₖ : V) α).mpr
          ⟨mem_prod_iff.mpr ⟨a, origin, b, other, rfl⟩, (atB a).symm⟩)
      · obtain ⟨x, edge⟩ := mem_range_iff.mp (onto.symm ▸ before)
        have hx := (mem_of_mem_functions function edge).1
        exact mem_range_of_kpair_mem ((functionGraphOver_apply _ out defined (⟨x, a⟩ₖ : V) z).mpr
          ⟨mem_prod_iff.mpr ⟨x, hx, a, origin, rfl⟩, ((atA x).trans (value_of_entry edge)).symm⟩)
  exact .inr ⟨compose square g, compose_function paired gfn, compose_onto gfn pairOnto gOnto⟩

/-- A carrier that absorbs pairs of its own elements first fails to
enumerate ordinals at a nonzero limit. -/
theorem carrierTheta_succClosed {X θ square a b : V} (least : CarrierTheta X θ)
    (origin : a ∈ X) (other : b ∈ X) (different : b ≠ a)
    (paired : square ∈ (X ×ˢ X) ^ X) (pairOnto : range square = X ×ˢ X) :
    θ ≠ ∅ ∧ OpenTuring.SetTheory.Rank.SuccClosed least.1.toOrdinal := by
  refine ⟨fun zero => least.2.1 (.inl zero), fun β before => ?_⟩
  have next : CarrierOrdinal X (β.succ : V) := by
    rcases least.2.2 (β : V) before with zero | ⟨f, function, onto⟩
    · have one : CarrierOrdinal X (SetTheory.succ (∅ : V)) := by
        have defined : ℒₛₑₜ-function₁[V] (fun _ => (∅ : V)) := by definability
        let g := functionGraphOver X (fun _ => (∅ : V)) defined
        have fn : g ∈ SetTheory.succ (∅ : V) ^ X :=
          functionGraphOver_function _ _ _ defined (fun _ _ => mem_succ_self _)
        refine .inr ⟨g, fn, mem_ext_iff.mpr (fun z => ?_)⟩
        constructor
        · intro hz
          obtain ⟨x, edge⟩ := mem_range_iff.mp hz
          exact (mem_of_mem_functions fn edge).2
        · intro hz
          have eq : z = ∅ := (mem_succ_iff.mp hz).resolve_right not_mem_empty
          subst z
          exact mem_range_of_kpair_mem ((functionGraphOver_apply _ _ defined a ∅).mpr ⟨origin, rfl⟩)
      change CarrierOrdinal X (SetTheory.succ (β : V))
      rwa [zero]
    · exact carrierOrdinal_successor origin other different paired pairOnto function onto
  have atMost : β.succ ≤ least.1.toOrdinal := by
    intro z hz
    rcases mem_succ_iff.mp hz with rfl | prev
    · exact before
    · exact least.1.toIsTransitive.transitive β.val before z prev
  refine lt_of_le_of_ne atMost fun eq => least.2.1 ?_
  have same : (β.succ : V) = θ := congrArg Ordinal.val eq
  exact same ▸ next

end OpenTuring.Theory.I0.Iteration
