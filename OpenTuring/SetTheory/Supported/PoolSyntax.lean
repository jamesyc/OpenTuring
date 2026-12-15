module
public import OpenTuring.SetTheory.Supported.PoolCodes

/-! Fixed first-order formulas for the pool codes and incidence.  These
syntax values are independent of the host model and carry no selected
definability parameters. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported.Pool

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def zeroDef : SetTheorySemisentence 1 := “x. ∀ y, y ∉ x”

def atomCodeDef : SetTheorySemisentence 3 :=
  “a prescribed tag. ∃ zero, !zeroDef zero ∧ ∃ payload,
    !kpair.dfn payload prescribed tag ∧ !kpair.dfn a zero payload”

def labelCodeDef : SetTheorySemisentence 5 :=
  “b reservoir slot prescribed tag. ∃ zero, !zeroDef zero ∧ ∃ one,
    !singleton.dfn one zero ∧ ∃ payload, !kpair.dfn payload prescribed tag ∧
    ∃ slotted, !kpair.dfn slotted slot payload ∧
    ∃ stored, !kpair.dfn stored reservoir slotted ∧ !kpair.dfn b one stored”

def isAtomDef : SetTheorySemisentence 1 := “a. ∃ prescribed tag, !atomCodeDef a prescribed tag”
def isLabelDef : SetTheorySemisentence 1 :=
  “b. ∃ reservoir slot prescribed tag, !labelCodeDef b reservoir slot prescribed tag”

def atomListDef : SetTheorySemisentence 2 :=
  “list a. ∃ payload, !kpair.π₂.dfn payload a ∧ !kpair.π₁.dfn list payload”

def labelListDef : SetTheorySemisentence 2 :=
  “list b. ∃ stored, !kpair.π₂.dfn stored b ∧
    ∃ slotted, !kpair.π₂.dfn slotted stored ∧
    ∃ payload, !kpair.π₂.dfn payload slotted ∧ !kpair.π₁.dfn list payload”

def incidenceDef : SetTheorySemisentence 2 :=
  “a b. (∃ list, !atomListDef list a ∧ b ∈ list) ∨ (∃ list, !labelListDef list b ∧ a ∈ list)”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem zeroDef_eval (x : V) : zeroDef.Evalb ![x] ↔ x = 0 := by
  change (∀ y, y ∉ x) ↔ x = 0
  constructor
  · intro absent
    apply mem_ext_iff.mpr
    intro y
    simp [absent y, zero_def]
  · intro same
    rw [same]
    exact fun _ member => not_mem_empty (by simpa only [zero_def] using member)

theorem zeroDef_defines : Defined (fun v : Fin 1 → V => v 0 = 0) zeroDef :=
  .mk (IsDefinedBy.of_vec_one zeroDef_eval)

theorem atomCode_defines :
    Defined (fun v : Fin 3 → V => v 0 = atomCode (v 1) (v 2)) atomCodeDef :=
  .mk fun v => by simp [atomCodeDef, zeroDef_defines.iff, kpair.defined.iff, atomCode]

theorem labelCode_defines :
    Defined (fun v : Fin 5 → V => v 0 = labelCode (v 1) (v 2) (v 3) (v 4)) labelCodeDef :=
  .mk fun v => by
    simp [labelCodeDef, zeroDef_defines.iff, singleton.defined.iff, kpair.defined.iff,
      labelCode, one_def, zero_def]

theorem isAtom_defines : Defined (fun v : Fin 1 → V => IsAtom (v 0)) isAtomDef :=
  .mk fun v => by simp [isAtomDef, atomCode_defines.iff, IsAtom]

theorem isLabel_defines : Defined (fun v : Fin 1 → V => IsLabel (v 0)) isLabelDef :=
  .mk fun v => by simp [isLabelDef, labelCode_defines.iff, IsLabel]

theorem atomList_defines : Defined (fun v : Fin 2 → V => v 0 = atomList (v 1)) atomListDef :=
  .mk fun v => by simp [atomListDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff, atomList]

theorem labelList_defines : Defined (fun v : Fin 2 → V => v 0 = labelList (v 1)) labelListDef :=
  .mk fun v => by simp [labelListDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff, labelList]

theorem incidence_defines : Defined (fun v : Fin 2 → V => Incidence (v 0) (v 1)) incidenceDef :=
  .mk fun v => by simp [incidenceDef, atomList_defines.iff, labelList_defines.iff, Incidence]

end OpenTuring.SetTheory.Supported.Pool
