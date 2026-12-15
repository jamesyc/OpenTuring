module
public import OpenTuring.FirstOrder.InternalQuantifiers
public import Foundation.Meta.ClProver

/-! Existential elimination under two fixed formula side conditions. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalQuantifiers
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := L)

theorem exs_imp_ctx₂! {C D : Formula V L} {φ : Semiformula V L 1} {ψ : Formula V L}
    (proof : T ⊢ C.shift 🡒 D.shift 🡒 φ.free 🡒 ψ.shift) :
    T ⊢ C 🡒 D 🡒 ∃¹ φ 🡒 ψ := by
  have combined : T ⊢ (C ⋏ D).shift 🡒 φ.free 🡒 ψ.shift := by
    simp only [Bootstrapping.Semiformula.shift_and]
    cl_prover [proof]
  have result := exs_imp_ctx! combined
  cl_prover [result]

theorem exs₂_imp_ctx₂! {C D : Formula V L} {φ : Semiformula V L 2} {ψ : Formula V L}
    (proof : T ⊢ C.shift.shift 🡒 D.shift.shift 🡒
      φ.shift.shift.subst ![&'0,&'1] 🡒 ψ.shift.shift) :
    T ⊢ C 🡒 D 🡒 ∃¹ ∃¹ φ 🡒 ψ := by
  have combined : T ⊢ (C ⋏ D).shift.shift 🡒
      φ.shift.shift.subst ![&'0,&'1] 🡒 ψ.shift.shift := by
    simp only [Bootstrapping.Semiformula.shift_and]
    cl_prover [proof]
  have result := exs₂_imp_ctx! combined
  cl_prover [result]

theorem imp_exs₂_of₄! {A B C D : Formula V L} {φ : Semiformula V L 2}
    (a b : Bootstrapping.Term V L)
    (proof : T ⊢ A 🡒 B 🡒 C 🡒 D 🡒 φ.subst ![a,b]) :
    T ⊢ A 🡒 B 🡒 C 🡒 D 🡒 ∃¹ ∃¹ φ :=
  Entailment.C_trans proof (Entailment.CCC_of_C_right
    (Entailment.CCC_of_C_right (Entailment.CCC_of_C_right (imp_exs₂! φ a b))))

end OpenTuring.FirstOrder.InternalQuantifiers
