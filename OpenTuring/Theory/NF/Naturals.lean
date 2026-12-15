module
public import OpenTuring.Theory.NF.NaturalSystem
public import OpenTuring.Theory.NF.Infinity
public import OpenTuring.Theory.NF.FiniteCardinal.Peano

/-! A homogeneous Peano domain derived from the finite-cardinal construction.
The induction field is restricted to predicates carrying actual stratified
formulas. It is a derived arithmetic interface, not an added NF model axiom. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.FiniteCardinal

variable {V : Type u} {E : V → V → Prop}


namespace SetModel
variable (model : SetModel E)
include model

noncomputable def classSuccessor (n : V) : V := (model.finiteSuccessor_exists n).choose

theorem classSuccessor_spec (n : V) : Successor E n (model.classSuccessor n) :=
  (model.finiteSuccessor_exists n).choose_spec

theorem classSuccessor_defined :
    Definable E (fun _ : Fin 2 => 0) (fun args => model.classSuccessor (args 0) = args 1) := by
  letI := model.nonempty
  exact (Definable.classSuccessor (E := E) (types := fun _ : Fin 2 => 0) 0 1 rfl).congr
    (fun args => ⟨fun spec => (model.classSuccessor_spec (args 0)).unique model.extensional spec,
      fun same => same ▸ model.classSuccessor_spec (args 0)⟩)

/-- Construct a homogeneous Peano domain from pure NF. Infinity is proved
internally before the successor injectivity argument is applied. -/
theorem naturalSystem_exists : Nonempty (NaturalSystem E) := by
  obtain ⟨empty, zero, domain, emptySpec, zeroSpec, natural⟩ := model.finiteCardinal_exists
  obtain ⟨universalSet, universal⟩ := model.universal_exists
  have infinite := model.universal_not_finite emptySpec zeroSpec natural universal
  refine ⟨⟨zero, domain, model.classSuccessor, natural.zero_mem, ?_, ?_, ?_,
    model.classSuccessor_defined, ?_⟩⟩
  · intro n member
    exact natural.successor_mem n _ member (model.classSuccessor_spec n)
  · intro n _ same
    exact (model.classSuccessor_spec n).ne_zero emptySpec zeroSpec same
  · intro n m hn hm same
    apply model.successor_injective_of_infinity emptySpec zeroSpec natural universal infinite hn hm
      (model.classSuccessor_spec n)
    exact same.symm ▸ model.classSuccessor_spec m
  · intro P defined base step
    apply model.natural_induction natural defined base
    intro n next member property successor
    have same := (model.classSuccessor_spec n).unique model.extensional successor
    exact same ▸ step n member property

noncomputable def naturalSystem : NaturalSystem E := Classical.choice model.naturalSystem_exists

end SetModel
end OpenTuring.Theory.NF
