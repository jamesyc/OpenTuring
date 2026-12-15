module
public import OpenTuring.SetTheory.Choice.EnumeratedHierarchy
public import OpenTuring.SetTheory.Order.LeastOrdinalFunction

/-! A definable global order from actual stage enumerations.  First
appearance and first enumeration index determine each element uniquely. -/
@[expose] public section

namespace OpenTuring.SetTheory.Choice.EnumeratedHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (h : EnumeratedHierarchy V)

theorem appears_defined : ℒₛₑₜ-relation[V] (fun x a => x ∈ h.stage a) := by
  let stageDef := h.stage_defined
  definability

noncomputable def appearance (x : V) : V :=
  leastOrdinalFunction (fun x a => x ∈ h.stage a) (appears_defined h) h.exhaustive x

theorem appearance_spec (x : V) :
    FirstOrdinal (fun x a => x ∈ h.stage a) x (h.appearance x) :=
  leastOrdinalFunction_spec (appears_defined h) h.exhaustive x

theorem appearance_defined : ℒₛₑₜ-function₁[V] h.appearance :=
  leastOrdinalFunction_defined (appears_defined h) h.exhaustive

theorem appearance_ordinal (x : V) : IsOrdinal (h.appearance x) :=
  (h.appearance_spec x).1

def EnumerationIndex (x i : V) : Prop :=
  i ∈ kpair.π₁ (kpair.π₂ (h.state (h.appearance x))) ∧
    (⟨(⟨(0 : V), i⟩ₖ : V), x⟩ₖ : V) ∈ kpair.π₂ (kpair.π₂ (h.state (h.appearance x)))

theorem enumerationIndex_defined : ℒₛₑₜ-relation[V] h.EnumerationIndex := by
  let stateDef := h.state_defined
  let firstDef := h.appearance_defined
  unfold EnumerationIndex
  definability

theorem enumerationIndex_exists (x : V) :
    ∃ i : Ordinal V, h.EnumerationIndex x (i : V) := by
  have cover : CoverCode (1 : V) (h.stage (h.appearance x))
      (kpair.π₂ (h.state (h.appearance x))) :=
    h.covers (h.appearance_ordinal x).toOrdinal
  have member : x ∈ h.stage (h.appearance x) := (h.appearance_spec x).2.1
  obtain ⟨p, edge⟩ := mem_range_iff.mp (cover.2.2.symm ▸ member)
  obtain ⟨c, hc, i, hi, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions cover.2.1 edge).1
  have c0 : c = 0 := by simpa [one_def, zero_def] using hc
  subst c
  exact ⟨(cover.1.of_mem hi).toOrdinal, hi, edge⟩

noncomputable def position (x : V) : V :=
  leastOrdinalFunction h.EnumerationIndex h.enumerationIndex_defined h.enumerationIndex_exists x

theorem position_spec (x : V) :
    FirstOrdinal h.EnumerationIndex x (h.position x) :=
  leastOrdinalFunction_spec h.enumerationIndex_defined h.enumerationIndex_exists x

theorem position_defined : ℒₛₑₜ-function₁[V] h.position :=
  leastOrdinalFunction_defined h.enumerationIndex_defined h.enumerationIndex_exists

theorem position_ordinal (x : V) : IsOrdinal (h.position x) :=
  (h.position_spec x).1

theorem appearance_position_injective {x y : V}
    (first : h.appearance x = h.appearance y) (second : h.position x = h.position y) : x = y := by
  have cover := h.covers (h.appearance_ordinal x).toOrdinal
  let graph := kpair.π₂ (kpair.π₂ (h.state (h.appearance x)))
  have function : IsFunction graph := IsFunction.of_mem cover.2.1
  have left : (⟨(⟨(0 : V), h.position x⟩ₖ : V), x⟩ₖ : V) ∈ graph :=
    (h.position_spec x).2.1.2
  have right : (⟨(⟨(0 : V), h.position x⟩ₖ : V), y⟩ₖ : V) ∈ graph := by
    change (⟨(⟨(0 : V), h.position x⟩ₖ : V), y⟩ₖ : V) ∈
      kpair.π₂ (kpair.π₂ (h.state (h.appearance x)))
    rw [first, second]
    exact (h.position_spec y).2.1.2
  exact IsFunction.unique (hf := function) left right

def GlobalOrder (x y : V) : Prop :=
  h.appearance x ∈ h.appearance y ∨
    h.appearance x = h.appearance y ∧ h.position x ∈ h.position y

theorem globalOrder_defined : ℒₛₑₜ-relation[V] h.GlobalOrder := by
  let firstDef := h.appearance_defined
  let positionDef := h.position_defined
  unfold GlobalOrder
  definability

theorem globalOrder_irrefl (x : V) : ¬h.GlobalOrder x x := by
  rintro (earlier | ⟨_, earlier⟩)
  · exact mem_irrefl _ earlier
  · exact mem_irrefl _ earlier

theorem globalOrder_compare (x y : V) :
    h.GlobalOrder x y ∨ x = y ∨ h.GlobalOrder y x := by
  rcases lt_trichotomy (h.appearance_ordinal x).toOrdinal (h.appearance_ordinal y).toOrdinal
      with before | same | after
  · exact .inl (.inl before)
  · have first := congrArg Ordinal.val same
    rcases lt_trichotomy (h.position_ordinal x).toOrdinal (h.position_ordinal y).toOrdinal
        with lower | equal | higher
    · exact .inl (.inr ⟨first, lower⟩)
    · exact .inr (.inl (h.appearance_position_injective first (congrArg Ordinal.val equal)))
    · exact .inr (.inr (.inr ⟨first.symm, higher⟩))
  · exact .inr (.inr (.inl after))

theorem globalOrder_trans {x y z : V} (xy : h.GlobalOrder x y) (yz : h.GlobalOrder y z) :
    h.GlobalOrder x z := by
  rcases xy with first | ⟨same, lower⟩ <;> rcases yz with second | ⟨equal, higher⟩
  · exact .inl ((h.appearance_ordinal z).toIsTransitive.transitive _ second _ first)
  · exact .inl (equal ▸ first)
  · exact .inl (same.symm ▸ second)
  · exact .inr ⟨same.trans equal,
      (h.position_ordinal z).toIsTransitive.transitive _ higher _ lower⟩

theorem globalOrder_asymmetric {x y : V} (xy : h.GlobalOrder x y) : ¬h.GlobalOrder y x :=
  fun yx => h.globalOrder_irrefl x (h.globalOrder_trans xy yx)

/-- Membership strictly increases the order because members occur at
earlier levels of the hierarchy. -/
theorem globalOrder_of_mem {x y : V} (member : x ∈ y) : h.GlobalOrder x y := by
  obtain ⟨β, before, inside⟩ := h.membersEarlier (h.appearance_ordinal y).toOrdinal x y
    (h.appearance_spec y).2.1 member
  have least := (h.appearance_spec x).2.2 (β : V) β.ordinal inside
  exact .inl (show (h.appearance_ordinal x).toOrdinal <
    (h.appearance_ordinal y).toOrdinal from lt_of_le_of_lt least before)

end OpenTuring.SetTheory.Choice.EnumeratedHierarchy
