module
public import OpenTuring.Theory.NF.Naturals
public import OpenTuring.SetTheory.FiniteCardinal.Presentation

/-! Keep the actual finite-cardinal presentation available to a uniform
object-language arithmetic reading. The Peano interface is derived from its
empty, zero, and least successor-closed domain. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.FiniteCardinal
variable {V : Type u} {E : V → V → Prop}

namespace SetModel
variable (model : SetModel E)
include model

theorem finitePresentation_exists : Nonempty (Presentation E) := by
  obtain ⟨empty, zero, domain, he, hz, hd⟩ := model.finiteCardinal_exists
  exact ⟨⟨empty, zero, domain, he, hz, hd⟩⟩

noncomputable def finitePresentation : Presentation E :=
  Classical.choice model.finitePresentation_exists

end SetModel

namespace FiniteArithmetic
variable (model : SetModel E) (data : Presentation E)

/-- The successor is the already constructed finite-cardinal successor on
the ambient carrier. The domain and zero remain the displayed canonical sets. -/
noncomputable def system : NaturalSystem E := {
    zero := data.zero
    domain := data.domain
    succ := model.classSuccessor
    zero_mem := data.natural.zero_mem
    succ_mem := fun n member => data.natural.successor_mem n _ member (model.classSuccessor_spec n)
    succ_ne_zero := fun n _ => (model.classSuccessor_spec n).ne_zero data.empty_spec data.zero_spec
    succ_injective := by
      obtain ⟨universalSet, universal⟩ := model.universal_exists
      have infinite := model.universal_not_finite data.empty_spec data.zero_spec data.natural universal
      intro n m hn hm same
      exact model.successor_injective_of_infinity data.empty_spec data.zero_spec data.natural
        universal infinite hn hm (model.classSuccessor_spec n) (same.symm ▸ model.classSuccessor_spec m)
    succ_defined := model.classSuccessor_defined
    induction := fun P defined base step => model.natural_induction data.natural defined base
      (fun n next member property successor =>
        (model.classSuccessor_spec n).unique model.extensional successor ▸ step n member property) }

@[simp] theorem system_zero : (system model data).zero = data.zero := rfl
@[simp] theorem system_domain : (system model data).domain = data.domain := rfl
@[simp] theorem system_succ (x : V) : (system model data).succ x = model.classSuccessor x := rfl

end FiniteArithmetic
end OpenTuring.Theory.NF
