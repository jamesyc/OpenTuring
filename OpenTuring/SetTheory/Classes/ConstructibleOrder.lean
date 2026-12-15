module
public import OpenTuring.SetTheory.Classes.ConstructibleEnumeration
public import OpenTuring.SetTheory.Order.HierarchyMinima
public import OpenTuring.SetTheory.Order.GlobalWellOrder

/-! The actual definable global order of the constructed host.  Its
comparisons use first occurrence in the represented hierarchy. -/
@[expose] public section

namespace OpenTuring.SetTheory.Choice.EnumeratedHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def globalWellOrder (h : EnumeratedHierarchy V) : DefinableGlobalWellOrder V where
  relation := h.GlobalOrder
  defined := h.globalOrder_defined
  irrefl := h.globalOrder_irrefl
  trans := h.globalOrder_trans
  compare := h.globalOrder_compare
  membership := h.globalOrder_of_mem
  least := h.globalOrder_least
  segment := h.predecessors
  segment_defined := h.predecessors_defined
  segment_spec := h.predecessors_spec

end OpenTuring.SetTheory.Choice.EnumeratedHierarchy

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => ConstructiblePoint (∅ : V)

local instance constructibleOrderZF : Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : V)

/-- A definable global order is produced from ambient ZF alone.  Its
sethood and class-minimum laws are consequences of the internal stage
construction, not new assumptions on the source model. -/
noncomputable def constructibleGlobalWellOrder : DefinableGlobalWellOrder Point :=
  (constructibleHierarchy (V := V)).globalWellOrder

end OpenTuring.SetTheory.Classes
