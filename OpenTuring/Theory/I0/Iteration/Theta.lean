module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.CarrierTheta
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassRestrictions
public import OpenTuring.SetTheory.Classes.Coded.SmallStageCovers

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem mem_stage_limit relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy



open OpenTuring.SetTheory.Rank (cumulativeLevel_mono)


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The proper map fixes the least ordinal outside the carrier's
surjective reach. Below it, each whole stage has a restriction in the
constructible class. -/
theorem Witness.theta_and_restrictions {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    ∃ (θ : ConstructiblePoint X) (g : V), CarrierTheta (basePoint X) θ ∧ θ.val ≠ ∅ ∧
      (∀ α : Ordinal V, α.val ∈ θ.val → α.succ.val ∈ θ.val) ∧ MapAt X U θ.val θ.val ∧
      Restricts X U θ.val θ.val g ∧
      (∀ a ∈ relativeConstructibleStage X θ.val, ∃ α ∈ θ.val, a ∈ relativeConstructibleStage X α) ∧
      ∀ α : Ordinal V, α.val ∈ θ.val →
        ∃ B g, RelativeConstructible X g ∧ Restricts X U (relativeConstructibleStage X α.val) B g := by
  letI := class_zf X
  let C := basePoint X
  obtain ⟨θ, least, unique⟩ := carrierTheta_exists_unique C
  let γ := w.heightOrdinal.toOrdinal
  have naturals := w.naturals_below_height
  have belowX (a : V) (ha : a ∈ (ω : V)) : a ∈ X :=
    w.carrier.symm ▸ cumulativeLevel_mono (le_of_lt γ.lt_succ) a (naturals a ha)
  obtain ⟨square, paired, onto⟩ := RankStage.class_carrier_square C γ closed naturals w.carrier
  have naturalIn : (ω : ConstructiblePoint X) ⊆ C :=
    fun a ha => belowX a.val
      ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show a.val ∈ (ω : ConstructiblePoint X).val from ha))
  have zero : (0 : ConstructiblePoint X) ∈ C := naturalIn _ zero_mem_ω
  have one : (1 : ConstructiblePoint X) ∈ C := naturalIn _ (ofNat_mem_ω 1)
  obtain ⟨nonempty, limit⟩ := carrierTheta_succClosed least zero one SetTheory.one_ne_zero paired onto
  have nonzero : θ.val ≠ ∅ := fun equal =>
    nonempty (Subtype.ext (equal.trans (TransitiveClass.empty_val (P := RelativeConstructible X)).symm))
  have closedTheta (α : Ordinal V) (inside : α.val ∈ θ.val) : α.succ.val ∈ θ.val := by
    let a : ConstructiblePoint X := ⟨α, OpenTuring.SetTheory.Classes.ordinal_in_class X α⟩
    let β := ((TransitiveClass.ordinal_iff a).mpr α.ordinal).toOrdinal
    have stepped := limit β (show β < least.1.toOrdinal from inside)
    have read : β.succ.val.val = α.succ.val := by
      rw [Ordinal.succ_val, TransitiveClass.succ_val, Ordinal.succ_val]; rfl
    exact read ▸ (show β.succ.val.val ∈ θ.val from stepped)
  have ordinal : IsOrdinal θ.val := (TransitiveClass.ordinal_iff θ).mp least.1
  have notSuccessor : θ.val ≠ SetTheory.succ (⋃ˢ θ.val) := by
    intro proposed
    have initial : ⋃ˢ θ.val ∈ θ.val :=
      Eq.mpr (congrArg (fun A : V => ⋃ˢ θ.val ∈ A) proposed) (mem_succ_self _)
    have next := closedTheta (ordinal.of_mem initial).toOrdinal initial
    have same : (ordinal.of_mem initial).toOrdinal.succ.val = θ.val := proposed.symm
    exact mem_irrefl θ.val (Eq.mp (congrArg (fun x : V => x ∈ θ.val) same) next)
  have exhausts : ∀ a ∈ relativeConstructibleStage X θ.val, ∃ α ∈ θ.val, a ∈ relativeConstructibleStage X α :=
    fun a ha => (mem_stage_limit X ordinal.toOrdinal nonzero notSuccessor a).mp ha
  have carrierFixed : w.classMap C = C := w.classMap_carrier
  have moved := (SetTheoryMap.relation w.classMap_elementary carrierTheta_defines
    (![C, θ] : Fin 2 → ConstructiblePoint X)).mp least
  change CarrierTheta (w.classMap C) (w.classMap θ) at moved
  rw [carrierFixed] at moved
  have fixed := unique (w.classMap θ) moved
  have fixedAt : MapAt X U θ.val θ.val := by
    have mapped := w.classMap_at θ
    rwa [fixed] at mapped
  obtain ⟨B, g, restriction⟩ := w.set_restriction (fun _ hx => class_mem θ.property hx)
  have rangeBound : range g ⊆ θ.val := by
    intro y hy
    obtain ⟨x, entry⟩ := mem_range_iff.mp hy
    have inside := (mem_of_mem_functions restriction.1 entry).1
    have mapped := (restriction.map_iff inside).mpr entry
    exact (w.map_mem_iff (class_mem θ.property inside) θ.property mapped fixedAt).mp inside
  have function : g ∈ θ.val ^ θ.val := mem_function_of_mem_function_of_subset
    (mem_function_range_of_mem_function restriction.1) rangeBound
  refine ⟨θ, g, least, nonzero, closedTheta, fixedAt, ⟨function, restriction.2⟩, exhausts, fun α ha => ?_⟩
  let β : ConstructiblePoint X := ⟨α.succ, OpenTuring.SetTheory.Classes.ordinal_in_class X α.succ⟩
  rcases least.2.2 β (closedTheta α ha) with zero | ⟨f, fn, onto⟩
  · have invalid : (α : V) ∈ (∅ : V) :=
      ((congrArg Subtype.val zero).trans TransitiveClass.empty_val) ▸ mem_succ_self (α : V)
    exact (not_mem_empty invalid).elim
  · obtain ⟨p, known, enumerates, exactRange⟩ :=
      carrier_enumerates_small_stage γ α α.succ (le_of_lt α.lt_succ) closed naturals w.carrier f
        ((class_function_iff f C β).mp fn) ((class_range_val f).symm.trans (congrArg Subtype.val onto))
    exact w.covered_restriction closed known enumerates exactRange

local notation "E" => (fun (a b : V) => a ∈ b)

end OpenTuring.Theory.I0.Iteration
