module
public import OpenTuring.SetTheory.Supported.LeastSupports
public import OpenTuring.SetTheory.Order.GlobalSelection

/-! A definable selector of least common supports. The parameter family is
an actual host set, and its fixed-object predicate is uniformly definable.
Selection returns the proved least support whenever it exists. The fallback
on other inputs does not assert that such inputs have a support. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def LeastFamilySupport (pool books height : V) (fixed : V → V → Prop) (parameters support : V) : Prop :=
  ClosedFiniteSupport pool books height (fun graph => ∀ parameter ∈ parameters, fixed parameter graph) support ∧
    ∀ other,
      ClosedFiniteSupport pool books height (fun graph => ∀ parameter ∈ parameters, fixed parameter graph) other →
        support ⊆ other

theorem leastFamilySupport_defined (pool books : V) {fixed : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] fixed) :
    ℒₛₑₜ-relation₃[V] (fun height parameters support => LeastFamilySupport pool books height fixed parameters support) := by
  let _ := defined
  let _ := closedTokens_defines (V := V) |>.to_definable
  let _ := internallyFinite_defined (V := V)
  let _ := fixes_defined (V := V)
  let _ := automorphisms_defines (V := V) |>.to_definable
  unfold LeastFamilySupport ClosedFiniteSupport Supports
  definability

theorem leastFamilySupport_unique {pool books height parameters first second : V}
    {fixed : V → V → Prop}
    (one : LeastFamilySupport pool books height fixed parameters first)
    (two : LeastFamilySupport pool books height fixed parameters second) : first = second :=
  least_support_unique one.1 one.2 two.1 two.2

theorem familySupportContext_defined (pool books : V) {fixed : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] fixed) :
    ℒₛₑₜ-relation[V] (fun context support =>
      LeastFamilySupport pool books (kpair.π₁ context) fixed (kpair.π₂ context) support) :=
  Language.DefinableRel₃.comp
    (P := fun height parameters support => LeastFamilySupport pool books height fixed parameters support)
    (hP := leastFamilySupport_defined pool books defined)
    (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction.projection 1)

noncomputable def selectFamilySupport (order : DefinableGlobalWellOrder V) (pool books : V)
    (fixed : V → V → Prop) (defined : ℒₛₑₜ-relation[V] fixed) (height parameters : V) : V :=
  order.select
    (fun context support => LeastFamilySupport pool books (kpair.π₁ context) fixed (kpair.π₂ context) support)
    (familySupportContext_defined pool books defined) (⟨height, parameters⟩ₖ : V)

theorem selectFamilySupport_defined (order : DefinableGlobalWellOrder V) (pool books : V)
    {fixed : V → V → Prop} (defined : ℒₛₑₜ-relation[V] fixed) :
    ℒₛₑₜ-function₂[V] (selectFamilySupport order pool books fixed defined) :=
  Language.DefinableFunction₁.comp
    (F := order.select
      (fun context support => LeastFamilySupport pool books (kpair.π₁ context) fixed (kpair.π₂ context) support)
      (familySupportContext_defined pool books defined))
    (hF := order.select_defined (familySupportContext_defined pool books defined))
    (Language.DefinableFunction₂.comp (F := kpair)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1))

theorem selectFamilySupport_spec (order : DefinableGlobalWellOrder V) (pool books : V)
    {fixed : V → V → Prop} (defined : ℒₛₑₜ-relation[V] fixed) {height parameters : V}
    (existsSupport : ∃ support, LeastFamilySupport pool books height fixed parameters support) :
    LeastFamilySupport pool books height fixed parameters
      (selectFamilySupport order pool books fixed defined height parameters) := by
  have selected := order.select_spec (familySupportContext_defined pool books defined) (⟨height, parameters⟩ₖ : V)
    (by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using existsSupport)
  simpa only [kpair.π₁_kpair, kpair.π₂_kpair, selectFamilySupport] using selected

theorem selectFamilySupport_eq (order : DefinableGlobalWellOrder V) (pool books : V)
    {fixed : V → V → Prop} (defined : ℒₛₑₜ-relation[V] fixed) {height parameters support : V}
    (least : LeastFamilySupport pool books height fixed parameters support) :
    selectFamilySupport order pool books fixed defined height parameters = support :=
  leastFamilySupport_unique (selectFamilySupport_spec order pool books defined ⟨support, least⟩) least

end OpenTuring.SetTheory.Supported
