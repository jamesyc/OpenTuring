module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.SetTheory.Coding.CodedRestrictions
public import OpenTuring.SetTheory.Coding.ElementaryOrdinals
public import OpenTuring.SetTheory.Classes.UltrapowerSyntax
public import OpenTuring.SetTheory.Coding.CodedElementarity
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics
public import OpenTuring.SetTheory.Rank.FoundationSyntax
public import OpenTuring.SetTheory.Classes.Coded.BoundedPreimage
public import OpenTuring.SetTheory.Rank.SuccessorClosure
public import OpenTuring.SetTheory.Classes.Coded.SetOperations
public import Foundation.FirstOrder.SetTheory.Ordinal
public import OpenTuring.SetTheory.Coding.AssignmentCode
public import OpenTuring.SetTheory.Coding.ElementarySets
public import OpenTuring.SetTheory.Coding.FiniteFormulaEncoding
public import OpenTuring.FirstOrder.MembershipElementarity
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.SetTheory.Classes.Coded.Sequences
public import OpenTuring.SetTheory.Rank.CodedLevels
public import Mathlib.Order.Defs.PartialOrder

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_inter class_sdiff relativeConstructible_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)

open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode OpenTuring.SetTheory.Coding.SetAssignments OpenTuring.SetTheory.Coding.SetElementarity
open OpenTuring.SetTheory.Classes (constructibleUltrafilterDef)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.RelativeSetOperations

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

@[expose] def UltrafilterOn (X U : V) : Prop :=
  X ∈ U ∧
    (∀ A ∈ U, A ⊆ X ∧ RelativeConstructible X A ∧ A ≠ ∅) ∧
    (∀ A ∈ U, ∀ B ∈ U, ∃ C ∈ U, C ⊆ A ∧ C ⊆ B) ∧
    (∀ A ∈ U, ∀ B, A ⊆ B → B ⊆ X → RelativeConstructible X B → B ∈ U) ∧
    (∀ A, A ⊆ X → RelativeConstructible X A → A ∈ U ∨ ∃ B ∈ U, ∀ t ∈ X, t ∈ B ↔ t ∉ A)

theorem ultrafilter_eval (X U : V) : constructibleUltrafilterDef.Evalb ![X, U] ↔ UltrafilterOn X U := by
  have empty (A : V) : isEmpty.Eval (fun _ : Fin 1 => A) Empty.elim ↔ A = ∅ := by
    simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := A))
  simp [constructibleUltrafilterDef, UltrafilterOn, isSubsetOf, subset_def, relativeConstructible_defines.iff,
    empty, Matrix.vec_single_eq_const, Matrix.comp_vecCons', Function.comp_def]

/-- Subsets of the carrier in the constructible class that contain the
seed after applying the coded rank embedding. -/
noncomputable def derivedMeasure (X code seed : V) : V :=
  sep (℘ X) (fun A => RelativeConstructible X A ∧ ∃ B, At E code A B ∧ seed ∈ B) (by
    have constructible := (relativeConstructible_defines (V := V)).to_definable
    have reads := At_definable (V := V)
    definability)

theorem mem_derivedMeasure (X code seed A : V) :
    A ∈ derivedMeasure X code seed ↔ A ⊆ X ∧ RelativeConstructible X A ∧ ∃ B, At E code A B ∧ seed ∈ B := by
  rw [derivedMeasure, mem_sep_iff, mem_power_iff]

/-- The seed test gives an ultrafilter once the images preserve the
Boolean operations on constructible subsets of the carrier. -/
theorem ultrafilter_of_seed_images {X U seed : V}
    (image : ∀ A : V, A ⊆ X → RelativeConstructible X A → V)
    (reads : ∀ A, A ∈ U ↔ ∃ (sub : A ⊆ X) (known : RelativeConstructible X A), seed ∈ image A sub known)
    (fixed : image X (subset_refl X) (base_in_class X) = X)
    (empty : ∀ A sub known, A = ∅ → image A sub known = ∅)
    (monotone : ∀ A B subA knownA subB knownB, A ⊆ B → image A subA knownA ⊆ image B subB knownB)
    (intersection : ∀ A B subA knownA subB knownB sub known,
      image (A ∩ B) sub known = image A subA knownA ∩ image B subB knownB)
    (complement : ∀ A subA knownA sub known,
      image (X \ A) sub known = image X (subset_refl X) (base_in_class X) \ image A subA knownA)
    (seedIn : seed ∈ X) : UltrafilterOn X U := by
  have read (A : V) (sub : A ⊆ X) (known : RelativeConstructible X A) :
      A ∈ U ↔ seed ∈ image A sub known :=
    (reads A).trans ⟨fun ⟨_, _, hit⟩ => hit, fun hit => ⟨sub, known, hit⟩⟩
  have carrier : seed ∈ image X (subset_refl X) (base_in_class X) := fixed.symm ▸ seedIn
  refine ⟨(read X (subset_refl X) (base_in_class X)).mpr carrier, ?_, ?_, ?_, ?_⟩
  · intro A belongs
    obtain ⟨sub, known, hit⟩ := (reads A).mp belongs
    refine ⟨sub, known, fun zero => ?_⟩
    have impossible : seed ∈ (∅ : V) := empty A sub known zero ▸ hit
    exact not_mem_empty impossible
  · intro A inA B inB
    obtain ⟨subA, knownA, hitA⟩ := (reads A).mp inA
    obtain ⟨subB, knownB, hitB⟩ := (reads B).mp inB
    have sub : A ∩ B ⊆ X := fun z hz => subA z (mem_inter_iff.mp hz).1
    have known := class_inter knownA knownB
    have hit : seed ∈ image (A ∩ B) sub known := by
      rw [intersection A B subA knownA subB knownB]
      exact mem_inter_iff.mpr ⟨hitA, hitB⟩
    exact ⟨A ∩ B, (read _ sub known).mpr hit, fun _ hz => (mem_inter_iff.mp hz).1,
      fun _ hz => (mem_inter_iff.mp hz).2⟩
  · intro A inA B inclusion subB knownB
    obtain ⟨subA, knownA, hitA⟩ := (reads A).mp inA
    exact (read B subB knownB).mpr (monotone A B subA knownA subB knownB inclusion seed hitA)
  · intro A subA knownA
    by_cases hits : seed ∈ image A subA knownA
    · exact .inl ((read A subA knownA).mpr hits)
    · have sub : X \ A ⊆ X := fun z hz => (mem_sdiff_iff.mp hz).1
      have known := class_sdiff (base_in_class X) knownA
      have hit : seed ∈ image (X \ A) sub known := by
        rw [complement A subA knownA]
        exact mem_sdiff_iff.mpr ⟨carrier, hits⟩
      exact .inr ⟨X \ A, (read _ sub known).mpr hit,
        fun t ht => mem_sdiff_iff.trans (and_iff_right ht)⟩

/-- A coded elementary map on a transitive domain containing the
constructible subsets of its fixed carrier derives a filter from a seed. -/
theorem derived_ultrafilter_on_domain {X D code seed : V} (coded : CodedElementary D code)
    (transitive : IsTransitive D) (contains : ∀ A ⊆ X, RelativeConstructible X A → A ∈ D)
    (fixed : At E code X X) (seedIn : seed ∈ X) : UltrafilterOn X (derivedMeasure X code seed) := by
  classical
  obtain ⟨f, reads, elementary⟩ := coded.decoded_elementary
  let point (A : V) (sub : A ⊆ X) (known : RelativeConstructible X A) : Domain E D := ⟨A, contains A sub known⟩
  let carrier := point X (subset_refl X) (base_in_class X)
  have carrierFixed : f carrier = carrier := Subtype.ext ((reads.at_iff carrier X).mp fixed)
  have decideMember (A : V) (sub : A ⊆ X) (known : RelativeConstructible X A) :
      A ∈ derivedMeasure X code seed ↔ seed ∈ (f (point A sub known)).val := by
    rw [mem_derivedMeasure]
    constructor
    · rintro ⟨_, _, B, edge, hits⟩
      exact ((reads.at_iff (point A sub known) B).mp edge).symm ▸ hits
    · intro hits
      exact ⟨sub, known, _, (reads.at_iff (point A sub known) _).mpr rfl, hits⟩
  refine ultrafilter_of_seed_images (fun A sub known => (f (point A sub known)).val)
    ?_ (congrArg Subtype.val carrierFixed) ?_ ?_ ?_ ?_ seedIn
  · intro A
    constructor
    · intro seen
      obtain ⟨sub, known, _⟩ := (mem_derivedMeasure _ _ _ _).mp seen
      exact ⟨sub, known, (decideMember A sub known).mp seen⟩
    · rintro ⟨sub, known, hit⟩
      exact (decideMember A sub known).mpr hit
  · intro A sub known zero
    exact elementary_preserves_empty transitive elementary (point A sub known) zero
  · intro A B subA knownA subB knownB included
    exact (elementary_preserves_subset transitive elementary (point A subA knownA) (point B subB knownB)).mp included
  · intro A B subA knownA subB knownB sub known
    exact preserves_inter transitive elementary
      (out := point (A ∩ B) sub known) (A := point A subA knownA) (B := point B subB knownB) rfl
  · intro A subA knownA sub known
    exact preserves_sdiff transitive elementary
      (out := point (X \ A) sub known) (A := carrier) (B := point A subA knownA) rfl

/-- At the double-successor rank, every subset of the rank carrier is
in the ambient domain of the embedding. -/
theorem derived_ultrafilter (γ : Ordinal V) {code seed : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (seedIn : seed ∈ cumulativeLevel (γ.succ : V)) :
    let X := cumulativeLevel (γ.succ : V)
    constructibleUltrafilterDef.Evalb ![X, derivedMeasure X code seed] := by
  let X := cumulativeLevel (γ.succ : V)
  let D := cumulativeLevel (γ.succ.succ : V)
  have shape : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  obtain ⟨f, reads, elementary⟩ := coded.decoded_elementary
  let carrier : Domain E D := ⟨X, shape.symm ▸ self_mem_power X⟩
  have fixed : f carrier = carrier := RankStatement.largest_fixed transitive elementary carrier fun A h =>
    mem_power_iff.mp (shape ▸ h)
  exact (ultrafilter_eval X _).mpr (derived_ultrafilter_on_domain (X := X) (D := D) coded transitive
    (by intro A sub _; rw [shape]; exact mem_power_iff.mpr sub)
    ((reads.at_iff carrier X).mpr (congrArg Subtype.val fixed)) seedIn)

/-- At a limit rank the graph of the restricted embedding is itself an
element of the next rank, so it can be used as the ultrapower seed. -/
theorem derived_seed (γ : Ordinal V) (closed : ∀ β < γ, β.succ < γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code) :
    let W := cumulativeLevel (γ : V)
    CodedElementary W (restrictedGraph code W) ∧ restrictedGraph code W ∈ cumulativeLevel (γ.succ : V) := by
  let W := cumulativeLevel (γ : V)
  let X := cumulativeLevel (γ.succ : V)
  let D := cumulativeLevel (γ.succ.succ : V)
  have powW : X = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  have powX : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  have transW : IsTransitive W := OpenTuring.SetTheory.Rank.level_transitive γ
  obtain ⟨f, reads, elementary⟩ := coded.decoded_elementary
  have xIn : X ∈ D := by rw [powX]; exact self_mem_power X
  have wIn : W ∈ X := by rw [powW]; exact self_mem_power W
  let carrier : Domain E D := ⟨X, xIn⟩
  let lower : Domain E D := ⟨W, transitive.transitive X xIn W wIn⟩
  have fixed : f carrier = carrier := RankStatement.largest_fixed transitive elementary carrier fun A inD =>
    mem_power_iff.mp (powX ▸ inD)
  have union : W = ⋃ˢ X := by rw [powW, union_power]
  have stageMap : (f lower).val = W := by
    have target := preserves_union transitive elementary (out := lower) (A := carrier) union
    rw [fixed] at target
    exact target.trans union.symm
  have stays : W ⊆ D := transitive.transitive W lower.property
  have images (x : V) (xIn : x ∈ W) (y : V) (h : At E code x y) : y ∈ W := by
    let pt : Domain E D := ⟨x, stays x xIn⟩
    have result := (elementary.mem_iff pt lower).mp xIn
    change (f pt).val ∈ (f lower).val at result
    rw [stageMap, (reads.at_iff pt y).mp h] at result
    exact result
  have rank : restrictedGraph code W ∈ X := by
    rw [powW, mem_power_iff]
    intro p hp
    have product : p ∈ W ×ˢ W := (mem_sep_iff.mp hp).1
    obtain ⟨x, xIn, y, yIn, rfl⟩ := mem_prod_iff.mp product
    exact pair_at_limit γ closed xIn yIn
  exact ⟨coded.restrictGraph transW stays lower.property ((reads.at_iff lower W).mpr stageMap) images, rank⟩

theorem ultrafilter_from_rank_embedding (γ : Ordinal V) (closed : ∀ β < γ, β.succ < γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code) :
    let X := cumulativeLevel (γ.succ : V)
    let seed := restrictedGraph code (cumulativeLevel (γ : V))
    constructibleUltrafilterDef.Evalb ![X, derivedMeasure X code seed] :=
  derived_ultrafilter γ coded (derived_seed γ closed coded).2

/-- The canonical seed pulls the image of every carrier element back
to that element. Only the restriction to the lower rank is needed. -/
theorem canonical_seed_recovers (γ : Ordinal V) (closed : ∀ β < γ, β.succ < γ) {code A B : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (aIn : A ∈ cumulativeLevel (γ.succ : V)) (atB : At E code A B) :
    boundedPreimage (cumulativeLevel (γ : V)) (restrictedGraph code (cumulativeLevel (γ : V))) B = A := by
  let W := cumulativeLevel (γ : V)
  let X := cumulativeLevel (γ.succ : V)
  let D := cumulativeLevel (γ.succ.succ : V)
  let k := restrictedGraph code W
  have wx : W ⊆ X := cumulativeLevel_mono (le_of_lt γ.lt_succ)
  have xd : X ⊆ D := cumulativeLevel_mono (le_of_lt γ.succ.lt_succ)
  have sub : A ⊆ W := mem_power_iff.mp (OpenTuring.SetTheory.Rank.level_succ γ ▸ aIn)
  obtain ⟨f, reads, elementary⟩ := coded.decoded_elementary
  obtain ⟨f₀, lowerReads, _⟩ := (derived_seed γ closed coded).1.decoded_elementary
  let a : Domain E D := ⟨A, xd A aIn⟩
  have reflects (t : V) (ht : t ∈ W) (u : V) (edge : At E k t u) : t ∈ A ↔ u ∈ B := by
    let x : Domain E D := ⟨t, xd t (wx t ht)⟩
    have meaning := elementary.mem_iff x a
    change t ∈ A ↔ (f x).val ∈ (f a).val at meaning
    rw [(reads.at_iff x u).mp ((restrictedGraph_at code W t u).mp edge).2.2,
      (reads.at_iff a B).mp atB] at meaning
    exact meaning
  apply mem_ext_iff.mpr
  intro t
  rw [mem_boundedPreimage_at]
  constructor
  · rintro ⟨within, u, atU, fromSeed⟩
    exact (reflects t within u fromSeed).mpr atU
  · intro inside
    have ht := sub t inside
    let x : Domain E W := ⟨t, ht⟩
    have entry := (lowerReads.at_iff x (f₀ x).val).mpr rfl
    exact ⟨ht, (f₀ x).val, (reflects t ht _ entry).mp inside, entry⟩

end OpenTuring.Theory.I0.Iteration
