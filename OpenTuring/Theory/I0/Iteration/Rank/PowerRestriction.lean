module
public import OpenTuring.SetTheory.Classes.TransitiveClassRanks
public import OpenTuring.SetTheory.Classes.Coded.TupleSemantics
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel
public import OpenTuring.Theory.I0.Iteration.Rank.StageRestriction

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage same_stage stages_subset stages_transitive)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At Domain)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "Point" => Domain E

@[expose] def stageSetStructure {D : V} : SetStructure (Point D) where
  mem y x := domainMem D x y

section
attribute [local instance] stageSetStructure

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem stage_mem {D : V} : (fun x y : Point D => x ∈ y) = domainMem D := rfl
end

attribute [local irreducible] MapAt

theorem Witness.map_mem_iff {height κ lower X U graph a b a' b' : V} (w : Witness height κ lower X U graph)
    (hasA : RelativeConstructible X a) (hasB : RelativeConstructible X b)
    (atA : MapAt X U a a') (atB : MapAt X U b b') : a ∈ b ↔ a' ∈ b' := by
  obtain ⟨α, inA, inB⟩ := same_stage hasA hasB
  obtain ⟨β, g, _, _, _, restriction, preserves⟩ := (stage_graphs X U).mp w.stages α α.ordinal
  obtain ⟨f, acts, elementary⟩ := restriction.elementary preserves
  let args : Fin 2 → Point (relativeConstructibleStage X (α : V)) := ![⟨a, inA⟩, ⟨b, inB⟩]
  have aValue : (f (args 0)).val = a' := (restriction.map_unique inA).unique (acts (args 0)) atA
  have bValue : (f (args 1)).val = b' := (restriction.map_unique inB).unique (acts (args 1)) atB
  have first : (args 0).val = a := rfl
  have second : (args 1).val = b := rfl
  simpa only [Formula.eval, domainMem, Function.comp_apply, first, second, aValue, bValue] using
    elementary (.mem 0 1) args

/-- The map on the constructible model's ordinals is nondecreasing
relative to the identity, by induction in the ambient model. -/
theorem Witness.ordinal_le_image {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (α β : Ordinal V) (edge : MapAt X U α β) : α ≤ β := by
  let R (a : V) := ∀ b, IsOrdinal b → MapAt X U a b → a ⊆ b
  have defined : ℒₛₑₜ-predicate[V] R := by
    have maps := map_at_definable X U
    unfold R
    definability
  have leImage : ∀ a : Ordinal V, R a.val := by
    apply transfinite_induction R defined
    intro a previous b bOrdinal atB x hx
    let i := (IsOrdinal.of_mem hx).toOrdinal
    obtain ⟨j, _, jOrdinal, mapped, _, _, _⟩ := (stage_graphs X U).mp w.stages i i.ordinal
    have mappedIn : j ∈ b := (w.map_mem_iff (OpenTuring.SetTheory.Classes.ordinal_in_class X i) (OpenTuring.SetTheory.Classes.ordinal_in_class X a) mapped atB).mp hx
    have earlier : i ≤ jOrdinal.toOrdinal := previous i hx j jOrdinal mapped
    exact lt_of_le_of_lt earlier (show jOrdinal.toOrdinal < bOrdinal.toOrdinal from mappedIn)
  exact leImage α β β.ordinal edge

private def powerFormula : Formula 2 :=
  .universal ((Formula.imp (.mem 0 1) (.universal (.imp (.mem 0 1) (.mem 0 3)))).conjunction
    (.imp (.universal (.imp (.mem 0 1) (.mem 0 3))) (.mem 0 1)))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem power_eval {D : V} (transitive : IsTransitive D) (args : Fin 2 → Point D) :
    powerFormula.eval (domainMem D) args ↔ ∀ z : Point D, z.val ∈ (args 0).val ↔ z.val ⊆ (args 1).val := by
  have subset (z : Point D) : (∀ y : Point D, y.val ∈ z.val → y.val ∈ (args 1).val) ↔
      z.val ⊆ (args 1).val :=
    ⟨fun h y hy => h ⟨y, transitive.transitive _ z.property _ hy⟩ hy, fun h y => h y.val⟩
  simp only [powerFormula, Formula.eval_universal, Formula.eval_conjunction, Formula.eval]
  exact forall_congr' fun z => (iff_iff_implies_and_implies.symm).trans (iff_congr Iff.rfl (subset z))

/-- The relative class's power set of its fixed carrier is fixed.
The target stage contains all members of the source stage because
the stage-index image is at least its preimage. -/
theorem Witness.fixes_class_power {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    letI := class_zf X
    MapAt X U (℘ (basePoint X)).val (℘ (basePoint X)).val := by
  letI := class_zf X
  let Xpoint := basePoint X
  let P := ℘ Xpoint
  obtain ⟨α, inP, inX⟩ := same_stage P.property Xpoint.property
  obtain ⟨b, g, bOrdinal, ordinalMap, _, restriction, preserves⟩ := (stage_graphs X U).mp w.stages α α.ordinal
  let β := bOrdinal.toOrdinal
  let D := relativeConstructibleStage X (α : V)
  let T := relativeConstructibleStage X b
  let args : Fin 2 → Point D := ![⟨P.val, inP⟩, ⟨X, inX⟩]
  obtain ⟨f, acts, elementary⟩ := restriction.elementary preserves
  have fixed : (f (args 1)).val = X := (restriction.map_unique inX).unique (acts (args 1)) w.fixesCarrier
  have before : powerFormula.eval (domainMem D) args := by
    apply (power_eval (stages_transitive X α) args).mpr
    intro z
    exact (TransitiveClass.power_mem_iff Xpoint z.val).trans
      (and_iff_left (show RelativeConstructible X z.val from ⟨α, α.ordinal, z.property⟩))
  have after := (power_eval (stages_transitive X β) (f ∘ args)).mp ((elementary powerFormula args).mp before)
  have reads (z : Point T) : z.val ∈ (f (args 0)).val ↔ z.val ∈ P.val := by
    have inClass : RelativeConstructible X z.val := ⟨b, bOrdinal, z.property⟩
    exact ((after z).trans (Iff.of_eq (congrArg (fun set : V => z.val ⊆ set) fixed))).trans
      ((TransitiveClass.power_mem_iff Xpoint z.val).trans (and_iff_left inClass)).symm
  have included : D ⊆ T := stages_subset X (w.ordinal_le_image α β ordinalMap)
  have image : (f (args 0)).val = P.val := by
    apply mem_ext_iff.mpr
    intro z
    refine ⟨fun h => (reads ⟨z, (stages_transitive X β).transitive _ (f (args 0)).property _ h⟩).mp h, ?_⟩
    intro h
    exact (reads ⟨z, included z ((stages_transitive X α).transitive P.val inP z h)⟩).mpr h
  exact image ▸ acts (args 0)

/-- There is a coded restriction on the relative model's next rank,
and its graph moves the original critical point. -/
theorem Witness.restricts_class_power {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    letI := class_zf X
    ∃ h, h ⊆ (℘ (basePoint X)).val ×ˢ (℘ (basePoint X)).val ∧
      CodedElementary (℘ (basePoint X)).val h ∧
      (∀ x ∈ (℘ (basePoint X)).val, ∀ y, At E h x y ↔ MapAt X U x y) ∧
      ∃ x ∈ X, ¬At E h x x := by
  letI := class_zf X
  let C := basePoint X
  let P := ℘ C
  have carrierTransitive : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ
  have transitive : IsTransitive P.val := TransitiveClass.power_transitive C carrierTransitive
  obtain ⟨h, bounds, coded, restriction⟩ := w.restricts_fixed_transitive P.property transitive w.fixes_class_power
  have xIn : κ ∈ X := by
    rw [w.carrier]
    exact (OpenTuring.SetTheory.Rank.cumulativeLevel_mono (le_of_lt w.heightOrdinal.toOrdinal.lt_succ))
      _ (w.lowerLevel ▸ w.moves_lower.1)
  have xPower : κ ∈ P.val := (TransitiveClass.power_mem_iff C κ).mpr
    ⟨carrierTransitive.transitive κ xIn, class_mem C.property xIn⟩
  exact ⟨h, bounds, coded, restriction, κ, xIn, fun edge => w.movesCritical ((restriction κ xPower κ).mp edge)⟩

end OpenTuring.Theory.I0.Iteration
