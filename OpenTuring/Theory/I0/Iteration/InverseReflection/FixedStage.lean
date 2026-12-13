module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Stages
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Theta

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage relativeConstructibleStage_defines stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel_mono)
open OpenTuring.SetTheory.Classes (relativeConstructibleStageDef)
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.RelativeHierarchy
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def BadIndex (C γ α : V) : Prop :=
  IsOrdinal α ∧ let S := relativeConstructibleStage C α
    ⋃ˢ C ∈ S ∧ C ∈ S ∧ γ ∈ S ∧ ∃ r ∈ S, ¬SolvesTable (⋃ˢ C) C γ r

def badIndexDef : SetTheorySemisentence 3 :=
  “C γ α. !IsOrdinal.dfn α ∧ ∃ W S, !sUnion.dfn W C ∧ !relativeConstructibleStageDef S C α ∧
    W ∈ S ∧ C ∈ S ∧ γ ∈ S ∧ ∃ r ∈ S, ¬!solvesTableDef W C γ r”

theorem badIndex_defines : ℒₛₑₜ-relation₃[V] BadIndex via badIndexDef :=
  .mk fun v => by simp [badIndexDef,BadIndex,IsOrdinal.defined.iff,sUnion.defined.iff,relativeConstructibleStage_defines.iff,
    solvesTable_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

@[expose] def FirstBadIndex (C γ α : V) : Prop := BadIndex C γ α ∧ ∀ b ∈ α, ¬BadIndex C γ b

private def firstBadDef : SetTheorySemisentence 3 :=
  “C γ α. !badIndexDef C γ α ∧ ∀ β ∈ α, ¬!badIndexDef C γ β”

private theorem firstBad_defines : ℒₛₑₜ-relation₃[V] FirstBadIndex via firstBadDef :=
  .mk fun v => by simp [firstBadDef,FirstBadIndex,badIndex_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem firstBad_unique {C γ α β : V} (h : FirstBadIndex C γ α) (k : FirstBadIndex C γ β) : α = β := by
  rcases lt_trichotomy h.1.1.toOrdinal k.1.1.toOrdinal with lt | eq | gt
  · exact (k.2 _ lt h.1).elim
  · exact congrArg Ordinal.val eq
  · exact (h.2 _ gt k.1).elim

private theorem exists_firstBad {C γ θ : V} {α : Ordinal V} (below : α.val ∈ θ) (ord : IsOrdinal θ)
    (h : BadIndex C γ α.val) : ∃ a ∈ θ, FirstBadIndex C γ a := by
  have d : ℒₛₑₜ-predicate[V] (BadIndex C γ) := by
    let _ := (badIndex_defines (V := V)).to_definable
    exact DefinableRel₃.comp (P := BadIndex) (DefinableFunction.const C) (DefinableFunction.const γ) (DefinableFunction.projection 0)
  obtain ⟨a,ok,minimal⟩ := exists_minimal (BadIndex C γ) d ⟨α,h⟩
  have lt : a < ord.toOrdinal := lt_of_le_of_lt (minimal α h) (show α < ord.toOrdinal from below)
  exact ⟨a.val,lt,ok,fun b hb earlier => (not_lt_of_ge (minimal earlier.1.toOrdinal earlier)) hb⟩

/-- The least offending stage is fixed by the actual proper map. The
only parameters in its definition are the fixed carrier and the length
below the critical point; the particular bad table can move. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.least_bad_stage_fixed {height κ W X U seed : V}
    (w : Witness height κ W X U seed) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    ∀ γ θ r : Point, γ.val ∈ κ → CarrierTheta C θ → ¬SolvesTable (⋃ˢ C) C γ r →
      ∃ a ∈ θ, FirstBadIndex C γ a ∧ w.classMap a = a ∧ w.classMap (relativeConstructibleStage C a) = relativeConstructibleStage C a := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  dsimp only
  intro γ θ r below least bad
  let δ := w.heightOrdinal.toOrdinal
  have trX : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive δ.succ
  have cIn : κ ∈ X := by
    rw [w.carrier]
    exact cumulativeLevel_mono (le_of_lt δ.lt_succ) κ (w.lowerLevel ▸ w.moves_lower.1)
  have sub := trX.transitive γ.val (trX.transitive κ cIn γ.val below)
  obtain ⟨α,small,s,g,h,hw,hc,hγ,failure⟩ := upper_bad_stage_below_theta δ closed w.naturals_below_height
    w.carrier γ θ r sub least bad
  have found := (bad_rule_in_stage (stages_transitive C α) s g h).mp failure
  rw [hw,hc,hγ] at found
  let level := relativeConstructibleStage C α.val
  have atα : BadIndex C γ α.val := ⟨α.ordinal,(congrArg (fun t => t ∈ level) hw).mp s.property,
    (congrArg (fun t => t ∈ level) hc).mp g.property,(congrArg (fun t => t ∈ level) hγ).mp h.property,found⟩
  obtain ⟨a,inθ,first⟩ := exists_firstBad small least.1 atα
  have fixesγ : w.classMap γ = γ := Subtype.ext (w.classMap_value _ _ (w.fixesBelow _ below))
  have moved := (SetTheoryMap.relation w.classMap_elementary firstBad_defines ![C,γ,a]).mp first
  change FirstBadIndex (w.classMap C) (w.classMap γ) (w.classMap a) at moved
  rw [w.classMap_carrier,fixesγ] at moved
  have eq := firstBad_unique moved first
  exact ⟨a,inθ,first,eq,fixes_constructible_stage w.classMap_elementary w.classMap_carrier eq⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
