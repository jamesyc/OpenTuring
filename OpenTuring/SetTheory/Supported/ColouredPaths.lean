module
public import OpenTuring.SetTheory.Supported.Descriptors
public import OpenTuring.SetTheory.Supported.CoordinateOrder

/-! Colours and their descriptor coordinates are determined by the
injective pool codes.  All displayed predicates have fixed source syntax. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def parentDataDef : SetTheorySemisentence 6 :=
  f“token gamma delta code args tail.
    delta = !sInter.dfn (!kpair.π₂.dfn token) ∧
    tail = !sdiff.dfn (!kpair.π₂.dfn token) (!singleton.dfn (!sInter.dfn (!kpair.π₂.dfn token))) ∧
    !kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₁.dfn token)) = !kpair.dfn gamma delta ∧
    !kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn (!kpair.π₁.dfn token))) = !kpair.dfn code args”

def colouredDef : SetTheorySemisentence 4 :=
  f“pool books level token. !tokenAtDef pool level token ∧
    !Pool.isLabelDef (!kpair.π₁.dfn token) ∧
    ∃ gamma delta code args tail, !parentDataDef token gamma delta code args tail ∧
      (∃ x, x ∈ tail) ∧ gamma ≠ delta ∧ gamma ∈ !sInter.dfn tail ∧
      !descriptorDef pool books gamma code args”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def ParentData (token gamma delta code args tail : V) : Prop :=
  delta = pathMinimum (tokenPath token) ∧ tail = pathTail (tokenPath token) ∧
    Pool.reservoir (tokenVertex token) = (⟨gamma, delta⟩ₖ : V) ∧
    Pool.slot (tokenVertex token) = (⟨code, args⟩ₖ : V)

def Coloured (pool books level token : V) : Prop := TokenAt pool level token ∧
  Pool.IsLabel (tokenVertex token) ∧ ∃ gamma delta code args tail,
    ParentData token gamma delta code args tail ∧ IsNonempty tail ∧ gamma ≠ delta ∧
      gamma ∈ pathMinimum tail ∧ Descriptor pool books gamma code args

theorem parentData_defines : Defined
    (fun v : Fin 6 → V => ParentData (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) parentDataDef :=
  .mk fun v => by
    simp [parentDataDef, sInter.defined.iff, sdiff.defined.iff, singleton.defined.iff, kpair.defined.iff,
      kpair.π₁.defined.iff, kpair.π₂.defined.iff,
      ParentData, pathMinimum, pathTail, tokenPath, tokenVertex, Pool.reservoir, Pool.slot]

theorem coloured_defines : Defined
    (fun v : Fin 4 → V => Coloured (v 0) (v 1) (v 2) (v 3)) colouredDef :=
  .mk fun v => by
    simp [colouredDef, tokenAtDef_defines.iff, Pool.isLabel_defines.iff, kpair.π₁.defined.iff,
      parentData_defines.iff, sInter.defined.iff, descriptor_defines.iff,
      Semiformula.eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ,
      Coloured, tokenVertex, pathMinimum, isNonempty_def]
    constructor
    · rintro ⟨typed, label, gamma, delta, code, args, tail, data, nonempty, different, below, descriptor⟩
      exact ⟨typed _ _ _ rfl rfl rfl, label, gamma, delta, code, args, tail,
        data _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl, nonempty, different, below,
        descriptor _ _ _ _ _ rfl rfl rfl rfl rfl⟩
    · rintro ⟨typed, label, gamma, delta, code, args, tail, data, nonempty, different, below, descriptor⟩
      refine ⟨?_, label, gamma, delta, code, args, tail, ?_, nonempty, different, below, ?_⟩
      · rintro _ _ _ rfl rfl rfl
        exact typed
      · rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
        exact data
      · rintro _ _ _ _ _ rfl rfl rfl rfl rfl
        exact descriptor

theorem coloured_defined : Language.Definable ℒₛₑₜ
    (fun v : Fin 4 → V => Coloured (v 0) (v 1) (v 2) (v 3)) := coloured_defines.to_definable

noncomputable def colourSource (token : V) : V := kpair.π₁ (Pool.reservoir (tokenVertex token))
noncomputable def colourCode (token : V) : V := kpair.π₁ (Pool.slot (tokenVertex token))
noncomputable def colourArguments (token : V) : V := kpair.π₂ (Pool.slot (tokenVertex token))

theorem ParentData.canonical {token gamma delta code args tail : V}
    (data : ParentData token gamma delta code args tail) :
    gamma = colourSource token ∧ delta = pathMinimum (tokenPath token) ∧
      code = colourCode token ∧ args = colourArguments token ∧ tail = pathTail (tokenPath token) := by
  refine ⟨?_, data.1, ?_, ?_, data.2.1⟩
  · simpa only [colourSource, kpair.π₁_kpair] using (congrArg kpair.π₁ data.2.2.1).symm
  · simpa only [colourCode, kpair.π₁_kpair] using (congrArg kpair.π₁ data.2.2.2).symm
  · simpa only [colourArguments, kpair.π₂_kpair] using (congrArg kpair.π₂ data.2.2.2).symm

theorem Coloured.parameters {pool books level token : V} (coloured : Coloured pool books level token) :
    ParentData token (colourSource token) (pathMinimum (tokenPath token))
      (colourCode token) (colourArguments token) (pathTail (tokenPath token)) ∧
    IsNonempty (pathTail (tokenPath token)) ∧ colourSource token ≠ pathMinimum (tokenPath token) ∧
    colourSource token ∈ pathMinimum (pathTail (tokenPath token)) ∧
    Descriptor pool books (colourSource token) (colourCode token) (colourArguments token) := by
  obtain ⟨gamma, delta, code, args, tail, data, nonempty, different, below, descriptor⟩ := coloured.2.2
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := data.canonical
  exact ⟨data, nonempty, different, below, descriptor⟩

theorem Coloured.proper {pool books level token : V} (coloured : Coloured pool books level token) : level ≠ 0 :=
  coloured.1.label_proper coloured.2.1

end OpenTuring.SetTheory.Supported
