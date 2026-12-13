module
public import OpenTuring.SetTheory.Classes.Coded.HullMaps
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierDiagramDefinition

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (a b : V) => a ∈ b)

private noncomputable def withFixedParameters (C p g : V) : V :=
  insert (⟨p, p⟩ₖ : V) (insert (⟨C, C⟩ₖ : V) g)

private theorem withFixedParameters_spec {j : V → V} {C p g : V}
    (fixC : j C = C) (fixP : j p = p) (function : g ∈ C ^ C)
    (carrier : ∀ a ∈ C, ∀ b, (⟨a, b⟩ₖ : V) ∈ g ↔ b = j a) :
    let D := insert p (insert C C)
    let f := withFixedParameters C p g
    f ∈ D ^ D ∧ ∀ a ∈ D, At E f a (j a) := by
  let D := insert p (insert C C)
  let f := withFixedParameters C p g
  have addCarrier : C ∈ D := mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl)))
  have addParam : p ∈ D := mem_insert.mpr (.inl rfl)
  have subsetC : C ⊆ D := fun a ha => mem_insert.mpr (.inr (mem_insert.mpr (.inr ha)))
  have bounded : f ⊆ D ×ˢ D := by
    intro z hz
    change z ∈ insert (⟨p,p⟩ₖ : V) (insert (⟨C,C⟩ₖ : V) g) at hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_prod_iff.mpr ⟨p, addParam, p, addParam, rfl⟩
    · rcases mem_insert.mp hz with rfl | hz
      · exact mem_prod_iff.mpr ⟨C, addCarrier, C, addCarrier, rfl⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function function _ hz)
        exact mem_prod_iff.mpr ⟨a, subsetC a ha, b, subsetC b hb, rfl⟩
  have edge (a : V) (ha : a ∈ D) (b : V) : (⟨a,b⟩ₖ : V) ∈ f ↔ b = j a := by
    constructor
    · intro hit
      change (⟨a,b⟩ₖ : V) ∈ insert (⟨p,p⟩ₖ : V) (insert (⟨C,C⟩ₖ : V) g) at hit
      rcases mem_insert.mp hit with eq | hit
      · obtain ⟨rfl,rfl⟩ := kpair_inj eq
        exact fixP.symm
      · rcases mem_insert.mp hit with eq | hit
        · obtain ⟨rfl,rfl⟩ := kpair_inj eq
          exact fixC.symm
        · exact (carrier a (mem_of_mem_functions function hit).1 b).mp hit
    · rintro rfl
      change (⟨a,j a⟩ₖ : V) ∈ insert (⟨p,p⟩ₖ : V) (insert (⟨C,C⟩ₖ : V) g)
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_insert.mpr (.inl (by rw [fixP]))
      · apply mem_insert.mpr
        right
        rcases mem_insert.mp ha with rfl | ha
        · exact mem_insert.mpr (.inl (by rw [fixC]))
        · exact mem_insert.mpr (.inr ((carrier a ha _).mpr rfl))
  refine ⟨mem_function.intro bounded ?_, fun a ha => (at_iff_mem_kpair _ _ _).mpr ((edge a ha _).mpr rfl)⟩
  intro a ha
  exact ⟨j a, (edge a ha _).mpr rfl, fun b hb => (edge a ha b).mp hb⟩

/-- Extend a carrier restriction to the hull of a fixed stage and
one fixed parameter. -/
noncomputable def hullMapFromCarrier (C S p g : V) : V :=
  hullMapGraph S S (insert p (insert C C)) (withFixedParameters C p g)

def hullMapFromCarrierDef : SetTheorySemisentence 5 :=
  “out C S p g. ∃ D base first second temp params,
    !insert.dfn base C C ∧ !insert.dfn D p base ∧ !kpair.dfn first C C ∧ !kpair.dfn second p p ∧
    !insert.dfn temp first g ∧ !insert.dfn params second temp ∧ !hullMapGraphDef out S S D params”

theorem hullMapFromCarrier_defines :
    DefinedFunction (fun v : Fin 4 → V => hullMapFromCarrier (v 0) (v 1) (v 2) (v 3)) hullMapFromCarrierDef :=
  .mk fun v => by simp [hullMapFromCarrierDef, hullMapFromCarrier, withFixedParameters,
    insert.defined.iff, kpair.defined.iff, hullMapGraph_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem hullMapFromCarrier_spec {j : V → V} (elementary : Elementary E j)
    (fixed : ∀ i ∈ (ω : V), j i = i) {C S p g : V} (fixC : j C = C) (fixS : j S = S) (fixP : j p = p)
    (function : g ∈ C ^ C) (carrier : ∀ a ∈ C, ∀ b, (⟨a,b⟩ₖ : V) ∈ g ↔ b = j a) :
    let H := definableHull (insert p (insert C C)) S
    hullMapFromCarrier C S p g ∈ H ^ H ∧
      ∀ a ∈ H, ∀ b, (⟨a,b⟩ₖ : V) ∈ hullMapFromCarrier C S p g ↔ b = j a := by
  let D := insert p (insert C C)
  let H := definableHull D S
  let m := hullMapFromCarrier C S p g
  obtain ⟨paramsFn, params⟩ := withFixedParameters_spec fixC fixP function carrier
  letI := IsFunction.of_mem paramsFn
  have result := hullMapGraph_spec (S := S) (D := D) elementary fixed params
  rw [fixS] at result
  have insertMaps (a b : V) : j (insert a b) = insert (j a) (j b) :=
    SetTheoryMap.preservesFunction elementary insert.defined ![a,b]
  have fixD : j D = D := by unfold D; rw [insertMaps, insertMaps, fixP, fixC]
  have fixH : j H = H := by
    have mapped := SetTheoryMap.preservesFunction elementary definableHull_defines ![D,S]
    change j H = definableHull (j D) (j S) at mapped
    rwa [fixD, fixS] at mapped
  have restriction : m ∈ S ^ H ∧ ∀ x ∈ H, ∀ y, (⟨x,y⟩ₖ : V) ∈ m ↔ y = j x := result
  have bounded : range m ⊆ H := by
    intro y hy
    obtain ⟨x, edge⟩ := mem_range_iff.mp hy
    have inside := (mem_of_mem_functions restriction.1 edge).1
    have value := (restriction.2 x inside y).mp edge
    have hit := (elementary.mem_iff x H).mp inside
    rwa [fixH, ← value] at hit
  exact ⟨mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function restriction.1) bounded, restriction.2⟩

/-- The map sequence on a fixed hull is determined by the canonical
carrier diagram with the same initial lower graph. -/
@[expose] def CanonicalHullDiagram (lower C S p seed maps : V) : Prop :=
  ∃ carrier, CanonicalCarrierDiagram lower C seed carrier ∧ Seq maps ∧ lh maps = (ω : V) ∧
    ∀ n ∈ (ω : V), znth maps n = hullMapFromCarrier C S p (znth carrier n)

def canonicalHullDiagramDef : SetTheorySemisentence 6 :=
  “low C S p seed maps. ∃ carrier N, !canonicalCarrierDiagramDef low C seed carrier ∧
    :Seq maps ∧ !isω N ∧ !lh.dfn N maps ∧ ∀ n ∈ N, ∃ g out,
      !znth.dfn g carrier n ∧ !hullMapFromCarrierDef out C S p g ∧ !znth.dfn out maps n”

theorem canonicalHullDiagram_defines :
    Defined (fun v : Fin 6 → V => CanonicalHullDiagram (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) canonicalHullDiagramDef :=
  .mk fun v => by simp [canonicalHullDiagramDef, CanonicalHullDiagram, canonicalCarrierDiagram_defines.iff,
    seq.defined.iff, ω.defined.iff, lh.defined.iff, znth.defined.iff, hullMapFromCarrier_defines.iff, eq_comm,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem expand_carrier_diagram {lower C S p seed carrier : V} (diagram : CanonicalCarrierDiagram lower C seed carrier) :
    ∃ maps, CanonicalHullDiagram lower C S p seed maps ∧
      ∀ n ∈ (ω : V), znth maps n = hullMapFromCarrier C S p (znth carrier n) := by
  let F (n : V) := hullMapFromCarrier C S p (znth carrier n)
  have defined : ℒₛₑₜ-function₁[V] F :=
    letI := (hullMapFromCarrier_defines (V := V)).to_definable
    DefinableFunction₄.comp (F := hullMapFromCarrier) (DefinableFunction.const C) (DefinableFunction.const S)
      (DefinableFunction.const p) (by definability)
  obtain ⟨maps, seq, len, reads⟩ := sequence_of_natural_function F defined
  exact ⟨maps, ⟨carrier, diagram, seq, len, reads⟩, reads⟩

theorem canonical_hull_diagram_unique {lower C S p seed maps other : V}
    (one : CanonicalHullDiagram lower C S p seed maps) (two : CanonicalHullDiagram lower C S p seed other) :
    maps = other := by
  obtain ⟨c, cData, seq, len, reads⟩ := one
  obtain ⟨d, dData, otherSeq, otherLen, otherReads⟩ := two
  have same := canonical_carrier_diagram_unique cData dData
  apply seq.lh_ext otherSeq (len.trans otherLen.symm)
  intro n a b atA atB
  have hn : n ∈ (ω : V) := len ▸ seq.lt_lh_of_mem atA
  rw [← seq.znth_eq_of_mem atA, ← otherSeq.znth_eq_of_mem atB, reads n hn, otherReads n hn, same]

theorem canonical_hull_diagram_tail {lower C S p seed maps tail : V}
    (before : CanonicalHullDiagram lower C S p seed maps)
    (after : CanonicalHullDiagram lower C S p (carrierLift lower seed seed) tail) :
    ∀ n ∈ (ω : V), znth tail n = znth maps (SetTheory.succ n) := by
  obtain ⟨carrier, current, _, _, reads⟩ := before
  obtain ⟨next, shifted, _, _, nextReads⟩ := after
  intro n hn
  rw [nextReads n hn, reads _ (ω_succ_closed hn), canonical_carrier_diagram_tail current shifted n hn]

end OpenTuring.Theory.I0.Iteration
