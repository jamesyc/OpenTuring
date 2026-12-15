module
public import OpenTuring.SetTheory.Supported.Decoding
public import OpenTuring.SetTheory.Supported.Literals

/-! Actual alternate extensions, obtained by separating labelled slots
and replacing each selected label by its literal litter. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

def labelReservoirDef : SetTheorySemisentence 2 := f“out label. out = !kpair.π₁.dfn (!kpair.π₂.dfn label)”
def labelSlotDef : SetTheorySemisentence 2 := f“out label. out = !kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn label))”

def chosenLabelDef : SetTheorySemisentence 7 :=
  f“pool books graph beta delta X label. label ∈ pool ∧ !Pool.isLabelDef label ∧
    !labelReservoirDef label = !kpair.dfn beta delta ∧
    !descriptorPairDef pool books beta (!labelSlotDef label) ∧
    ∃ x ∈ X, !kpair.dfn (!labelSlotDef label) x ∈ graph”

def alternateDef : SetTheorySemisentence 7 :=
  f“out pool books graph beta delta X. ∀ object, object ∈ out ↔ ∃ label,
    !chosenLabelDef pool books graph beta delta X label ∧ !literalDef object pool label”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def ChosenLabel (pool books graph beta delta X label : V) : Prop :=
  label ∈ Pool.labels pool ∧ Pool.reservoir label = (⟨beta, delta⟩ₖ : V) ∧
    DescriptorPair pool books beta (Pool.slot label) ∧
    ∃ x ∈ X, (⟨Pool.slot label, x⟩ₖ : V) ∈ graph

theorem labelReservoir_defines : ℒₛₑₜ-function₁[V] (Pool.reservoir : V → V) via labelReservoirDef :=
  .mk fun v => by simp [labelReservoirDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff, Pool.reservoir]

theorem labelSlot_defines : ℒₛₑₜ-function₁[V] (Pool.slot : V → V) via labelSlotDef :=
  .mk fun v => by simp [labelSlotDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff, Pool.slot]

theorem chosenLabel_defines : Defined
    (fun v : Fin 7 → V => ChosenLabel (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) chosenLabelDef :=
  .mk fun v => by
    simp [chosenLabelDef, Pool.isLabel_defines.iff, labelReservoir_defines.iff,
      labelSlot_defines.iff, descriptorPair_defines.iff, kpair.defined.iff, ChosenLabel, Pool.mem_labels, and_assoc]

theorem chosenLabel_parameter_defined (pool books graph beta delta X : V) :
    ℒₛₑₜ-predicate[V] (ChosenLabel pool books graph beta delta X) := by
  let _ := labelReservoir_defines (V := V) |>.to_definable
  let _ := labelSlot_defines (V := V) |>.to_definable
  let _ := descriptorPair_defined (V := V)
  let _ : ℒₛₑₜ-predicate[V] (DescriptorPair pool books beta) :=
    Language.DefinableRel₄.comp (P := DescriptorPair) (Language.DefinableFunction.const pool)
      (Language.DefinableFunction.const books) (Language.DefinableFunction.const beta)
      (Language.DefinableFunction.projection 0)
  unfold ChosenLabel
  definability

noncomputable def selectedLabels (pool books graph beta delta X : V) : V :=
  sep (Pool.labels pool) (ChosenLabel pool books graph beta delta X)
    (chosenLabel_parameter_defined pool books graph beta delta X)

theorem mem_selectedLabels {pool books graph beta delta X label : V} :
    label ∈ selectedLabels pool books graph beta delta X ↔ ChosenLabel pool books graph beta delta X label := by
  rw [selectedLabels, mem_sep_iff]
  exact ⟨And.right, fun chosen => ⟨chosen.1, chosen⟩⟩

noncomputable def alternate (pool books graph beta delta X : V) : V :=
  repl (literal pool) (by
    let _ := literal_defined (V := V)
    exact Language.DefinableFunction₂.comp (Language.DefinableFunction.const pool)
      (Language.DefinableFunction.projection 0)) (selectedLabels pool books graph beta delta X)

theorem mem_alternate {pool books graph beta delta X object : V} :
    object ∈ alternate pool books graph beta delta X ↔
      ∃ label, ChosenLabel pool books graph beta delta X label ∧ object = literal pool label := by
  rw [alternate, repl_spec]
  simp only [mem_selectedLabels]

theorem alternate_defines : Defined
    (fun v : Fin 7 → V => v 0 = alternate (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) alternateDef :=
  .mk fun v => by
    simp [alternateDef, chosenLabel_defines.iff, literal_defines.iff,
      Semiformula.eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ,
      mem_ext_iff (y := alternate (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)), mem_alternate]
    constructor
    · intro h object
      constructor
      · intro member
        obtain ⟨label, chosen, same⟩ := (h object).mp member
        exact ⟨label, chosen _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl,
          same _ _ _ rfl rfl rfl⟩
      · rintro ⟨label, chosen, same⟩
        apply (h object).mpr
        refine ⟨label, ?_, ?_⟩
        · rintro _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
          exact chosen
        · rintro _ _ _ rfl rfl rfl
          exact same
    · intro h object
      constructor
      · intro member
        obtain ⟨label, chosen, same⟩ := (h object).mp member
        refine ⟨label, ?_, ?_⟩
        · rintro _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
          exact chosen
        · rintro _ _ _ rfl rfl rfl
          exact same
      · rintro ⟨label, chosen, same⟩
        exact (h object).mpr ⟨label, chosen _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl,
          same _ _ _ rfl rfl rfl⟩

theorem alternate_empty (pool books graph beta delta : V) : alternate pool books graph beta delta ∅ = ∅ := by
  apply mem_ext_iff.mpr
  intro object
  constructor
  · intro member
    obtain ⟨_, chosen, _⟩ := mem_alternate.mp member
    obtain ⟨x, impossible, _⟩ := chosen.2.2.2
    exact (not_mem_empty impossible).elim
  · exact fun member => (not_mem_empty member).elim

end OpenTuring.SetTheory.Supported
