module
public import OpenTuring.FirstOrder.InternalQuantifierContexts

/-! Internal proof rules comparing two represented value graphs. A
calculated graph can replace a numeral graph inside existential membership
when its outputs agree on the supplied membership predicate. No equality
axioms, model semantics, or total-domain interpretation are assumed. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalGraphMembership
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalQuantifiers
open _root_.FFL.FirstOrder.Entailment
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := L)

theorem prop_graph_forward {C N G M : Formula V L}
    (computed : T ⊢ C 🡒 N 🡒 G) : T ⊢ C 🡒 (N ⋏ M) 🡒 (G ⋏ M) := by
  cl_prover [computed]

theorem prop_graph_backward {C N G H M O : Formula V L}
    (computed : T ⊢ C 🡒 N 🡒 G)
    (coherent : T ⊢ C 🡒 G 🡒 H 🡒 (M 🡘 O)) :
    T ⊢ N 🡒 C 🡒 (H ⋏ O) 🡒 (N ⋏ M) := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  have n : [H ⋏ O,C,N] ⊢[T] N := Entailment.FiniteContext.by_axm (by simp)
  have c : [H ⋏ O,C,N] ⊢[T] C := Entailment.FiniteContext.by_axm₁
  have both : [H ⋏ O,C,N] ⊢[T] H ⋏ O := Entailment.FiniteContext.by_axm₀
  have g := Entailment.FiniteContext.of' computed ⨀ c ⨀ n
  have equivalence := Entailment.FiniteContext.of' coherent ⨀ c ⨀ g ⨀ Entailment.K_left both
  exact Entailment.K_intro n (Entailment.K_right equivalence ⨀ Entailment.K_right both)

theorem exists_graph_iff {C : Formula V L} {numeric graph member : Semiformula V L 1}
    (inhabited : T ⊢ ∃¹ numeric)
    (computed : T ⊢ C.shift 🡒 numeric.free 🡒 graph.free)
    (coherent : T ⊢ C.shift.shift 🡒
      graph.shift.shift.subst ![&'1] 🡒 graph.shift.shift.subst ![&'0] 🡒
      (member.shift.shift.subst ![&'1] 🡘 member.shift.shift.subst ![&'0])) :
    T ⊢ C 🡒 (∃¹ (numeric ⋏ member) 🡘 ∃¹ (graph ⋏ member)) := by
  have forward : T ⊢ C 🡒 ∃¹ (numeric ⋏ member) 🡒 ∃¹ (graph ⋏ member) := by
    apply exs_imp_ctx!
    simp only [Bootstrapping.Semiformula.shift_exs]
    apply imp_exs_of₂! (&'0)
    simpa [Bootstrapping.Semiformula.free] using prop_graph_forward computed
  have backward : T ⊢ C 🡒 ∃¹ (graph ⋏ member) 🡒 ∃¹ (numeric ⋏ member) := by
    refine ?_ ⨀ inhabited
    apply exs_imp!
    simp only [Bootstrapping.Semiformula.shift_imp,Bootstrapping.Semiformula.shift_exs]
    apply exs_imp_ctx₂!
    simp only [Bootstrapping.Semiformula.shift_exs]
    apply imp_exs_of₃! (&'1)
    have shifted : T ⊢ C.shift.shift 🡒 numeric.shift.shift.subst ![&'1] 🡒
        graph.shift.shift.subst ![&'1] := by
      simpa [Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs]
        using TProof.shift! computed
    simp [Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs]
    exact prop_graph_backward (C := C.shift.shift)
      (N := numeric.shift.shift.subst ![&'1]) (G := graph.shift.shift.subst ![&'1])
      (H := graph.shift.shift.subst ![&'0]) (M := member.shift.shift.subst ![&'1])
      (O := member.shift.shift.subst ![&'0]) shifted coherent
  exact Entailment.CK_of_C_of_C forward backward

end OpenTuring.FirstOrder.InternalGraphMembership
