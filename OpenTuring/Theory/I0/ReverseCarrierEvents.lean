module
public import OpenTuring.Theory.I0.ReverseSelection

/-! Measured comparisons of preimages on the rank carrier. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank OpenTuring.FirstOrder.MembershipFragment
open OpenTuring.SetTheory.RankStage
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X U : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "ClassPoint" => ConstructiblePoint X
local notation "C" => basePoint X

theorem large_iff_event_measured (filter : ConstructibleUltrafilter X U) {predicate : ClassPoint → Prop}
    (described : ℒₛₑₜ-predicate[ClassPoint] predicate) :
    Large U predicate ↔ (sep C predicate described).val ∈ U := by
  let E := sep C predicate described
  have reads (t : ClassPoint) : t ∈ E ↔ t ∈ C ∧ predicate t := mem_sep_iff
  constructor
  · rintro ⟨A,hA,p⟩
    have sub : A.val ⊆ E.val := by
      intro t ht
      let pt : ClassPoint := ⟨t,class_mem A.property ht⟩
      exact (reads pt).mpr ⟨(filter.confined A.val hA).1 t ht,p pt ht⟩
    have bound : E.val ⊆ X := by
      intro t ht
      exact ((reads ⟨t,class_mem E.property ht⟩).mp ht).1
    exact filter.upward A.val hA E.val sub bound E.property
  · intro h
    exact ⟨E,h,fun t ht => ((reads t).mp ht).2⟩

theorem rankDerivedMeasure_test (γ : Ordinal V) {g seed a : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (sub : a ⊆ cumulativeLevel γ.succ.val)
    (known : RelativeConstructible (cumulativeLevel γ.succ.val) a) :
    a ∈ rankDerivedMeasure (cumulativeLevel γ.succ.val) g seed ↔
      seed ∈ (graphMap fn ⟨a,(OpenTuring.SetTheory.Rank.level_succ γ.succ).symm ▸ mem_power_iff.mpr sub⟩).val := by
  rw [mem_rankDerivedMeasure]
  let p : StagePoint (cumulativeLevel γ.succ.succ.val) :=
    ⟨a,(OpenTuring.SetTheory.Rank.level_succ γ.succ).symm ▸ mem_power_iff.mpr sub⟩
  constructor
  · rintro ⟨_,_,b,entry,hit⟩
    have eq := (exists_unique_of_mem_function fn a p.property).unique (graphMap_entry fn p) entry
    exact eq.symm ▸ hit
  · exact fun hit => ⟨sub,known,_,graphMap_entry fn p,hit⟩

attribute [local irreducible] preimageMemEventFormula preimageConstantEventFormula

/-- The preimage representatives of two carrier points compare by
membership modulo the rank-derived measure exactly as the points do. -/
theorem rank_preimage_member (γ : Ordinal V) {g seed : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g)
    (seedIn : seed ∈ cumulativeLevel γ.succ.val)
    (seedFn : seed ∈ cumulativeLevel γ.val ^ cumulativeLevel γ.val)
    (lookup : ∀ x ∈ cumulativeLevel γ.val, ∀ y, ⟨x,y⟩ₖ ∈ seed ↔ ⟨x,y⟩ₖ ∈ g) :
    let X := cumulativeLevel γ.succ.val
    ∀ [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {a b : ConstructiblePoint X}
      (_ha : a.val ∈ X) (_hb : b.val ∈ X),
      Large (rankDerivedMeasure X g seed)
        (fun t => boundedPreimage (rankLowerPoint γ) t a ∈ boundedPreimage (rankLowerPoint γ) t b) ↔ a ∈ b := by
  dsimp only
  intro _ a b ha hb
  let W := cumulativeLevel γ.val
  let X := cumulativeLevel γ.succ.val
  let D := cumulativeLevel γ.succ.succ.val
  let j := graphMap fn
  have tr : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  have xShape : X = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  have dShape : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have xd : X ⊆ D := cumulativeLevel_mono (le_of_lt γ.succ.lt_succ)
  have lowerIn : W ∈ X := xShape.symm ▸ mem_power_iff.mpr (subset_refl W)
  let lowerClass := rankLowerPoint γ
  let pred (t : ConstructiblePoint X) := boundedPreimage lowerClass t a ∈ boundedPreimage lowerClass t b
  have predDef : ℒₛₑₜ-predicate pred :=
    Language.DefinableRel.comp (P := Membership.mem)
      (boundedPreimage_section_definable lowerClass b) (boundedPreimage_section_definable lowerClass a)
  let E := sep (basePoint X) pred predDef
  have bounded : E.val ⊆ X := by
    intro t ht
    let p : ConstructiblePoint X := ⟨t,class_mem E.property ht⟩
    have law : p ∈ basePoint X ∧ pred p := mem_sep_iff.mp (show p ∈ E from ht)
    exact law.1
  let c : StagePoint D := ⟨X,dShape.symm ▸ mem_power_iff.mpr (subset_refl X)⟩
  let w : StagePoint D := ⟨W,xd _ lowerIn⟩
  let p : StagePoint D := ⟨a.val,xd _ ha⟩
  let q : StagePoint D := ⟨b.val,xd _ hb⟩
  let e : StagePoint D := ⟨E.val,dShape.symm ▸ mem_power_iff.mpr bounded⟩
  have fixedC := graphMap_fixes_previous_level γ fn elementary c.property
  have union : W = ⋃ˢ X := by rw [xShape,union_powerset]
  have fixedW := graphMap_fixes_union tr fn elementary w c union fixedC
  have preIn (t y : V) : boundedPreimage W t y ∈ X :=
    xShape.symm ▸ mem_power_iff.mpr (fun _ inside => (mem_boundedPreimage.mp inside).1)
  let args : Fin 5 → StagePoint D := ![e,c,w,p,q]
  have before : preimageMemEventFormula.eval (domainMem D) args := by
    apply (preimageMemEventFormula_eval tr args (fun t _ => preIn t a.val)
      (fun t _ => preIn t b.val)).mpr
    intro t ht
    let s : ConstructiblePoint X := ⟨t,class_mem (base_in_class X) ht⟩
    change t ∈ E.val ↔ boundedPreimage W t a.val ∈ boundedPreimage W t b.val
    have read : s ∈ E ↔ s ∈ basePoint X ∧ pred s := mem_sep_iff
    refine (read.trans (and_iff_right ht)).trans ?_
    change (boundedPreimage lowerClass s a).val ∈ (boundedPreimage lowerClass s b).val ↔ _
    rw [class_preimage_val,class_preimage_val]
    rfl
  have mapped : j ∘ args = ![j e,c,w,j p,j q] := by
    funext i
    exact Fin.cases rfl (fun i => Fin.cases fixedC (fun i => Fin.cases fixedW
      (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i) i) i) i
  have after := (graphMap_fragment fn elementary preimageMemEventFormula args).mp before
  change preimageMemEventFormula.eval _ (j ∘ args) at after
  rw [mapped] at after
  have test := (preimageMemEventFormula_eval tr ![j e,c,w,j p,j q] (fun t _ => preIn t (j p).val)
    (fun t _ => preIn t (j q).val)).mp after seed seedIn
  change seed ∈ (j e).val ↔ boundedPreimage W seed (j p).val ∈ boundedPreimage W seed (j q).val at test
  rw [boundedPreimage_of_seed γ fn elementary seedFn lookup ha (graphMap_entry fn p),
    boundedPreimage_of_seed γ fn elementary seedFn lookup hb (graphMap_entry fn q)] at test
  exact (large_iff_event_measured (rank_derived_ultrafilter γ fn elementary seedIn) predDef).trans
    ((rankDerivedMeasure_test γ fn bounded E.property).trans test)

/-- The preimage of the image of a carrier point agrees with the constant
representative on a set in the rank-derived measure. -/
theorem rank_preimage_constant (γ : Ordinal V) {g seed : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g)
    (seedIn : seed ∈ cumulativeLevel γ.succ.val)
    (seedFn : seed ∈ cumulativeLevel γ.val ^ cumulativeLevel γ.val)
    (lookup : ∀ x ∈ cumulativeLevel γ.val, ∀ y, ⟨x,y⟩ₖ ∈ seed ↔ ⟨x,y⟩ₖ ∈ g) :
    let X := cumulativeLevel γ.succ.val
    ∀ [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {a b : ConstructiblePoint X}
      (_ha : a.val ∈ X) (_hb : b.val ∈ X) (_edge : (⟨a.val,b.val⟩ₖ : V) ∈ g),
      Large (rankDerivedMeasure X g seed) (fun t => a = boundedPreimage (rankLowerPoint γ) t b) := by
  dsimp only
  intro _ a b ha hb edge
  let W := cumulativeLevel γ.val
  let X := cumulativeLevel γ.succ.val
  let D := cumulativeLevel γ.succ.succ.val
  let j := graphMap fn
  have tr : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  have xShape : X = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  have dShape : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have xd : X ⊆ D := cumulativeLevel_mono (le_of_lt γ.succ.lt_succ)
  have lowerIn : W ∈ X := xShape.symm ▸ mem_power_iff.mpr (subset_refl W)
  let lowerClass := rankLowerPoint γ
  let pred (t : ConstructiblePoint X) := a = boundedPreimage lowerClass t b
  have predDef : ℒₛₑₜ-predicate pred :=
    Language.DefinableRel.comp (P := Eq)
      (DefinableFunction.const a) (boundedPreimage_section_definable lowerClass b)
  let E := sep (basePoint X) pred predDef
  have bounded : E.val ⊆ X := by
    intro t ht
    let p : ConstructiblePoint X := ⟨t,class_mem E.property ht⟩
    have law : p ∈ basePoint X ∧ pred p := mem_sep_iff.mp (show p ∈ E from ht)
    exact law.1
  let c : StagePoint D := ⟨X,dShape.symm ▸ mem_power_iff.mpr (subset_refl X)⟩
  let w : StagePoint D := ⟨W,xd _ lowerIn⟩
  let p : StagePoint D := ⟨a.val,xd _ ha⟩
  let q : StagePoint D := ⟨b.val,xd _ hb⟩
  let e : StagePoint D := ⟨E.val,dShape.symm ▸ mem_power_iff.mpr bounded⟩
  have fixedC := graphMap_fixes_previous_level γ fn elementary c.property
  have union : W = ⋃ˢ X := by rw [xShape,union_powerset]
  have fixedW := graphMap_fixes_union tr fn elementary w c union fixedC
  let args : Fin 5 → StagePoint D := ![e,c,w,q,p]
  have before : preimageConstantEventFormula.eval (domainMem D) args := by
    apply (preimageConstantEventFormula_eval tr args).mpr
    intro t ht
    let input : ConstructiblePoint X := ⟨t,class_mem (base_in_class X) ht⟩
    change t ∈ E.val ↔ a.val = boundedPreimage W t b.val
    have read : input ∈ E ↔ input ∈ basePoint X ∧ pred input := mem_sep_iff
    refine (read.trans (and_iff_right ht)).trans ?_
    change a = boundedPreimage lowerClass input b ↔ _
    rw [Subtype.ext_iff, class_preimage_val]
    rfl
  have mapped : j ∘ args = ![j e,c,w,j q,j p] := by
    funext i
    exact Fin.cases rfl (fun i => Fin.cases fixedC (fun i => Fin.cases fixedW
      (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i) i) i) i
  have after := (graphMap_fragment fn elementary preimageConstantEventFormula args).mp before
  change preimageConstantEventFormula.eval _ (j ∘ args) at after
  rw [mapped] at after
  have test := (preimageConstantEventFormula_eval tr ![j e,c,w,j q,j p]).mp after seed seedIn
  change seed ∈ (j e).val ↔ (j p).val = boundedPreimage W seed (j q).val at test
  rw [boundedPreimage_of_seed γ fn elementary seedFn lookup hb (graphMap_entry fn q)] at test
  have image : (j p).val = b.val :=
    (exists_unique_of_mem_function fn a.val p.property).unique (graphMap_entry fn p) edge
  exact (large_iff_event_measured (rank_derived_ultrafilter γ fn elementary seedIn) predDef).mpr
    ((rankDerivedMeasure_test γ fn bounded E.property).mpr (test.mpr image))

end OpenTuring.Theory.I0
