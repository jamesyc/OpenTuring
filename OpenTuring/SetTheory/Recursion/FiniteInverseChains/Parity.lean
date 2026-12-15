module
public import OpenTuring.SetTheory.Recursion.FiniteInverseChains.Depth
public import OpenTuring.SetTheory.Omega.ParityArithmetic

/-! The parity of a uniquely determined internal inverse depth, with
its exact flip under one actual inverse step. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.FiniteInverseChains

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (parity)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Even (relation : V → V → Prop) (state : V) : Prop := parity (depth relation state) = 0

def Odd (relation : V → V → Prop) (state : V) : Prop := parity (depth relation state) = 1

theorem even_defined {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation) :
    ℒₛₑₜ-predicate[V] (Even relation) := by
  let _ := depth_defined defined functional
  unfold Even
  definability

theorem odd_defined {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation) :
    ℒₛₑₜ-predicate[V] (Odd relation) := by
  let _ := depth_defined defined functional
  unfold Odd
  definability

theorem even_or_odd (relation : V → V → Prop) (state : V) : Even relation state ∨ Odd relation state :=
  OpenTuring.OmegaInterpretation.parity_values (depth_finite relation state)

theorem odd_iff_not_even (relation : V → V → Prop) (state : V) :
    Odd relation state ↔ ¬Even relation state := by
  constructor
  · intro odd even
    exact SetTheory.zero_ne_one (even.symm.trans odd)
  · intro missing
    exact (even_or_odd relation state).resolve_left missing

theorem even_iff_not_odd (relation : V → V → Prop) (state : V) :
    Even relation state ↔ ¬Odd relation state := by
  constructor
  · intro even odd
    exact (odd_iff_not_even relation state).mp odd even
  · intro missing
    exact (even_or_odd relation state).resolve_right missing

theorem even_terminal {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation)
    {state : V} (terminal : ∀ next, ¬relation state next) : Even relation state := by
  rw [Even,depth_terminal defined functional terminal,OpenTuring.OmegaInterpretation.parity_zero]

theorem even_step_iff {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation)
    {state next : V} (edge : relation state next)
    (terminating : ∃ count, HasDepth relation next count) :
    Even relation state ↔ Odd relation next := by
  rw [Even,Odd,depth_succ defined functional edge terminating]
  exact OpenTuring.OmegaInterpretation.parity_succ_zero_iff (depth_finite relation next)

theorem odd_step_iff {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation)
    {state next : V} (edge : relation state next)
    (terminating : ∃ count, HasDepth relation next count) :
    Odd relation state ↔ Even relation next := by
  rw [Even,Odd,depth_succ defined functional edge terminating]
  exact OpenTuring.OmegaInterpretation.parity_succ_one_iff (depth_finite relation next)

theorem parity_flip {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation) (functional : Functional relation)
    {state next : V} (edge : relation state next)
    (terminating : ∃ count, HasDepth relation next count) :
    Even relation state ↔ ¬Even relation next :=
  (even_step_iff defined functional edge terminating).trans (odd_iff_not_even relation next)

theorem even_iff_double_depth (relation : V → V → Prop) (state : V) :
    Even relation state ↔ ∃ half ∈ (ω : V),
      depth relation state = OpenTuring.OmegaInterpretation.add half half :=
  OpenTuring.OmegaInterpretation.parity_zero_iff_double (depth_finite relation state)

theorem odd_iff_successor_double_depth (relation : V → V → Prop) (state : V) :
    Odd relation state ↔ ∃ half ∈ (ω : V),
      depth relation state = succ (OpenTuring.OmegaInterpretation.add half half) :=
  OpenTuring.OmegaInterpretation.parity_one_iff_successor_double (depth_finite relation state)

end OpenTuring.SetTheory.Recursion.FiniteInverseChains
