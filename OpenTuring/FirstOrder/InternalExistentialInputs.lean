module
public import OpenTuring.FirstOrder.InternalQuantifierContexts

/-! Three side conditions during internal existential elimination. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalQuantifiers
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}

theorem exs_imp_ctx₃! {A B C : Formula V L} {φ : Semiformula V L 1} {ψ : Formula V L}
    (proof : T ⊢ A.shift 🡒 B.shift 🡒 C.shift 🡒 φ.free 🡒 ψ.shift) :
    T ⊢ A 🡒 B 🡒 C 🡒 ∃¹ φ 🡒 ψ := by
  have combined : T ⊢ (A ⋏ B).shift 🡒 C.shift 🡒 φ.free 🡒 ψ.shift := by
    simp only [Bootstrapping.Semiformula.shift_and]
    cl_prover [proof]
  have result := exs_imp_ctx₂! combined
  cl_prover [result]

end OpenTuring.FirstOrder.InternalQuantifiers
