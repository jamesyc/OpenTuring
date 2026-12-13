module
public import OpenTuring.Theory.I0.WitnessEvaluation
public import OpenTuring.Theory.I0.Seed
public import OpenTuring.SetTheory.Rank.FoundationRankMap
public import OpenTuring.SetTheory.Graphs.BoundedPreimage

/-! The lower restriction generates the proper ultrapower. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (atDef)

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint TransitiveClass)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Rank

attribute [local irreducible] MapAt

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
attribute [local irreducible] boundedPreimage Witness.classMap

variable {height κ lower X U graph : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "W" => ConstructiblePoint X
local notation "C" => basePoint X

private def preimageGraphDef : SetTheorySemisentence 4 :=
  “c d a g. ∀ t ∈ c, ∃ p, !boundedPreimageDef p d t a ∧ !atDef g t p”

private theorem preimage_graph_read (c D a g : W) :
    preimageGraphDef.Evalb ![c,D,a,g] ↔ ∀ t ∈ c, (⟨t, boundedPreimage D t a⟩ₖ : W) ∈ g := by
  simp [preimageGraphDef, boundedPreimage_defines.iff, at_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

omit [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem Witness.carrier_eq_power_lower (w : Witness height κ lower X U graph) : X = ℘ lower :=
  w.carrier.trans ((OpenTuring.SetTheory.Rank.level_succ w.heightOrdinal.toOrdinal).trans (congrArg power w.lowerLevel.symm))

private theorem Witness.lowerPoint_val (w : Witness height κ lower X U graph) :
    (⋃ˢ (C : W)).val = lower := by
  rw [class_sUnion_val]
  change ⋃ˢ X = lower
  rw [w.carrier_eq_power_lower, union_powerset]

private theorem Witness.fixesLowerPoint (w : Witness height κ lower X U graph) :
    w.classMap (⋃ˢ (C : W)) = ⋃ˢ (C : W) := by
  have fixed : w.classMap C = C := Subtype.ext (w.classMap_value C w.fixesCarrier)
  have law := w.classMap_definable_function sUnion.defined (![C] : Fin 1 → W)
  have args : w.classMap ∘ (![C] : Fin 1 → W) = ![C] := by
    simp [Matrix.vec_single_eq_const, Function.comp_def, fixed]
  rw [args] at law
  exact law

private theorem Witness.recoverAtLowerSeed (w : Witness height κ lower X U graph)
    (a : W) (ha : a.val ∈ X) :
    boundedPreimage (⋃ˢ (C : W)) (⟨graph, w.proper⟩ : W) (w.classMap a) = a := by
  let D := ⋃ˢ (C : W)
  let S : W := ⟨graph, w.proper⟩
  change boundedPreimage D S (w.classMap a) = a
  apply mem_ext_iff.mpr
  intro t
  have lowerMem : t ∈ D ↔ t.val ∈ lower :=
    Iff.of_eq (congrArg (fun d : V => t.val ∈ d) w.lowerPoint_val)
  have lookup (tIn : t ∈ D) : (⟨t, w.classMap t⟩ₖ : W) ∈ S :=
    (class_entry_iff S t (w.classMap t)).mpr
      ((w.restriction.map_iff (lowerMem.mp tIn)).mp (w.classMap_at t))
  have mem_iff : t ∈ a ↔ w.classMap t ∈ w.classMap a := by
    exact w.classMap_elementary “x y. x ∈ y” ![t, a]
  rw [mem_boundedPreimage]
  constructor
  · rintro ⟨tIn, y, hy, atY⟩
    have eq : y = w.classMap t := Subtype.ext
      ((exists_unique_of_mem_function w.restriction.1 t.val (lowerMem.mp tIn)).unique
        ((class_entry_iff S t y).mp atY) ((class_entry_iff S t (w.classMap t)).mp (lookup tIn)))
    rw [eq] at hy
    exact mem_iff.mpr hy
  · intro ht
    have ha' : a.val ∈ ℘ lower := Eq.mp (congrArg (fun d : V => a.val ∈ d) w.carrier_eq_power_lower) ha
    have below := lowerMem.mpr ((mem_power_iff.mp ha') t.val ht)
    exact ⟨below, w.classMap t, mem_iff.mp ht, lookup below⟩

private theorem Witness.preimageGraph_image (w : Witness height κ lower X U graph)
    (a g : W) (original : ∀ t ∈ (C : W), (⟨t, boundedPreimage (⋃ˢ (C : W)) t a⟩ₖ : W) ∈ g) :
    ∀ t ∈ (C : W), (⟨t, boundedPreimage (⋃ˢ (C : W)) t (w.classMap a)⟩ₖ : W) ∈ w.classMap g := by
  let D := ⋃ˢ (C : W)
  have fixC : w.classMap C = C := Subtype.ext (w.classMap_value C w.fixesCarrier)
  have fixD : w.classMap D = D := w.fixesLowerPoint
  have mapped := (w.classMap_elementary preimageGraphDef ![C,D,a,g]).mp
    ((preimage_graph_read C D a g).mpr original)
  have args : w.classMap ∘ (![C,D,a,g] : Fin 4 → W) = ![C,D,w.classMap a,w.classMap g] := by
    simp [Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def, fixC, fixD]
  rw [args] at mapped
  exact (preimage_graph_read C D (w.classMap a) (w.classMap g)).mp mapped

/-- Every carrier point is recovered by a bounded preimage under the lower graph. -/
theorem Witness.proper_seed_represents_carrier (w : Witness height κ lower X U graph)
    (closed : ∀ α < w.heightOrdinal.toOrdinal, α.succ < w.heightOrdinal.toOrdinal)
    (a : W) (ha : a.val ∈ X) :
    ∃ f : Representative X, f.graph ∈ ((C : W) ^ C : W) ∧
      (⟨⟨graph, w.proper⟩, a⟩ₖ : W) ∈ w.classMap f.graph := by
  let D := ⋃ˢ (C : W)
  let F (t : W) := boundedPreimage D t a
  have defined : ℒₛₑₜ-function₁[W] F := by
    let : ℒₛₑₜ-function₃[W] boundedPreimage := boundedPreimage_defines.to_definable
    exact DefinableFunction₃.comp (F := boundedPreimage) (DefinableFunction.const D)
      (DefinableFunction.projection 0) (DefinableFunction.const a)
  have within (t : W) : F t ∈ (C : W) := by
    have sub : (F t).val ⊆ D.val :=
      (TransitiveClass.subset_iff (F t) D).mp (fun _ hz => (mem_boundedPreimage.mp hz).1)
    have subset : (F t).val ⊆ lower :=
      Eq.mp (congrArg (fun d : V => (F t).val ⊆ d) w.lowerPoint_val) sub
    have inside : (F t).val ∈ ℘ lower := mem_power_iff.mpr subset
    exact Eq.mpr (congrArg (fun d : V => (F t).val ∈ d) w.carrier_eq_power_lower) inside
  have relation : ℒₛₑₜ-relation[W] (fun t z => z = F t) := defined.retraction ![1,0]
  have total (t : W) (_ : t ∈ C) : ∃! z, z ∈ (C : W) ∧ z = F t :=
    ⟨F t, ⟨within t,rfl⟩, fun _ h => h.2⟩
  obtain ⟨p, fn, read⟩ := OpenTuring.SetTheory.Recursion.functionFromRelation relation total
  have ambient := (class_function_iff p C C).mp fn
  let f : Representative X := ⟨p, mem_function_range_of_mem_function ambient⟩
  have original (t : W) (ht : t ∈ C) : (⟨t, F t⟩ₖ : W) ∈ f.graph :=
    (read t (F t)).mpr ⟨ht,within t,rfl⟩
  have fInto : f.graph ∈ ((C : W) ^ C : W) := fn
  let seed : W := ⟨graph,w.proper⟩
  have edge : (⟨seed, boundedPreimage D seed (w.classMap a)⟩ₖ : W) ∈ w.classMap f.graph :=
    w.preimageGraph_image a f.graph original seed (w.seed_mem_carrier closed)
  have recovers : boundedPreimage D seed (w.classMap a) = a := w.recoverAtLowerSeed a ha
  exact ⟨f, fInto, Eq.mp (congrArg (fun b : W => (⟨seed,b⟩ₖ : W) ∈ w.classMap f.graph) recovers) edge⟩

/-- The lower graph generates every class point through a representative. -/
theorem Witness.proper_seed_generates (w : Witness height κ lower X U graph)
    (closed : ∀ α < w.heightOrdinal.toOrdinal, α.succ < w.heightOrdinal.toOrdinal) (y : W) :
    ∃ f : Representative X, (⟨⟨graph, w.proper⟩, y⟩ₖ : W) ∈ w.classMap f.graph := by
  obtain ⟨seed, inside, evaluates⟩ := w.ultrapower_evaluation_point
  obtain ⟨index, into, indexAt⟩ := w.proper_seed_represents_carrier closed seed inside
  obtain ⟨r, rfl⟩ := w.ultrapowerValue_onto y
  let p := SetTheory.compose index.graph r.graph
  have total : p ∈ ((range r.graph : W) ^ C : W) := compose_function into r.class_function
  let f : Representative X := ⟨p, mem_function_range_of_mem_function ((class_function_iff p C (range r.graph)).mp total)⟩
  have law := w.classMap_definable_function compose_defines (![index.graph,r.graph] : Fin 2 → W)
  have mapped : w.classMap p = SetTheory.compose (w.classMap index.graph) (w.classMap r.graph) := by
    exact law
  refine ⟨f, ?_⟩
  change _ ∈ w.classMap p
  rw [mapped, kpair_mem_compose_iff]
  exact ⟨seed, indexAt, evaluates r⟩

end OpenTuring.Theory.I0
