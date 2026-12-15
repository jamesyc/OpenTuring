module
public import OpenTuring.Theory.I0.WitnessData
public import OpenTuring.FirstOrder.MembershipEquivalence

/-! Transfer of the proper ultrapower witness across membership equivalences. -/
@[expose] public section
namespace OpenTuring.Theory.I0
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Witness.of_membership_equiv (e : V ≃ M) (edges : ∀ a b, a ∈ b ↔ e a ∈ e b) {height κ W X U g : V}
    (w : Witness height κ W X U g) : Witness (e height) (e κ) (e W) (e X) (e U) (e g) := by
  let env : Fin 6 → V := ![height,κ,W,X,U,g]
  have h := (OpenTuring.FirstOrder.MembershipFragment.equiv_realize e edges witnessDataDef env).mp ((witnessData_defines.iff env).mpr w)
  exact (witnessData_defines.iff (e ∘ env)).mp h

end OpenTuring.Theory.I0
