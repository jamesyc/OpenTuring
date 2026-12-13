module
public import OpenTuring.Calculus.CGB2.Named.Compilation
public import OpenTuring.Calculus.CGB2.Named.Closure
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Named.ClosedContext
open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.SevenHead.Generic
open OpenTuring.Calculus.CGB2.Named OpenTuring.Calculus.CGB2.Named.Debruijn

abbrev pureLogic := extensionLogic OpenTuring.ClassicalProof.Named.CGB2Proof (fun h => h) (fun a h => .mp h a) OpenTuring.ClassicalProof.Named.CGB2Proof.gen

def universal (p : FOFormula) : FOFormula := closeNames p.freshVar p

theorem universal_closed (p : FOFormula) (x : Nat) : (universal p).hasFree x = false :=
  closeNames_closed p x

theorem closure_elim {Ax : FOFormula → Prop} {Γ : List FOFormula} {p : FOFormula} (n : Nat)
    (proof : ND Ax Γ (closeNames n p)) : ND Ax Γ p := by
  induction n with
  | zero => exact proof
  | succ n ih => exact ih (ND.allE_same_any proof)

theorem universal_instance (p : FOFormula) : OpenTuring.ClassicalProof.Named.CGB2Proof (OpenTuring.ClassicalProof.Named.cI (toCGB2 (universal p)) (toCGB2 p)) := by
  have proof : ND (fun _ => False) [] (.imp (universal p) p) :=
    .impI (closure_elim p.freshVar ND.hyp0)
  exact (compile_nd (fun h => h) (fun a h => .mp h a) OpenTuring.ClassicalProof.Named.CGB2Proof.gen
    (fun _ h => h.elim) proof).empty

theorem vacuity (p : FOFormula) (x : Nat) (closed : p.hasFree x = false) :
    OpenTuring.ClassicalProof.Named.CGB2Proof (OpenTuring.ClassicalProof.Named.cI (toCGB2 p) (OpenTuring.ClassicalProof.Named.cQ x (toCGB2 p))) := by
  have proof : ND (fun _ => False) [] (.imp p (.all x p)) := ND.vacQuant_free closed
  exact (compile_nd (fun h => h) (fun a h => .mp h a) OpenTuring.ClassicalProof.Named.CGB2Proof.gen
    (fun _ h => h.elim) proof).empty

/-- Whole theories can be compiled under a fixed closed context. The GEN
case uses proved vacuity for the hypotheses, including their bound labels. -/
theorem compile {Ax : FOFormula → Prop} (premises : List FOFormula)
    (closed : ∀ p ∈ premises, ∀ x, p.hasFree x = false)
    (axioms : ∀ p, Ax p → pureLogic.Ctx (premises.map toCGB2) (toCGB2 p))
    {p : FOFormula} (proof : ND Ax [] p) : pureLogic.Ctx (premises.map toCGB2) (toCGB2 p) := by
  let base {q} (h : OpenTuring.ClassicalProof.Named.CGB2Proof q) : pureLogic.Ctx (premises.map toCGB2) q := .thm h
  let mp {a b} (ha : pureLogic.Ctx (premises.map toCGB2) a)
      (hab : pureLogic.Ctx (premises.map toCGB2) (OpenTuring.ClassicalProof.Named.cI a b)) := Logic.Ctx.mp ha hab
  have gen (x : Nat) {q : Nat} (h : pureLogic.Ctx (premises.map toCGB2) q) :
      pureLogic.Ctx (premises.map toCGB2) (OpenTuring.ClassicalProof.Named.cQ x q) := by
    apply h.generalize x
    intro code member
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp member
    exact vacuity p x (closed p hp x)
  exact (compile_nd base mp gen axioms proof).empty

/-- Discharging leftmost assumptions successively reverses the finite prefix. -/
theorem discharge {premises : List Nat} {p : Nat} (proof : pureLogic.Ctx premises p) :
    OpenTuring.ClassicalProof.Named.CGB2Proof (premises.reverse.foldr OpenTuring.ClassicalProof.Named.cI p) := by
  induction premises generalizing p with
  | nil => exact proof.empty
  | cons q qs ih =>
    simpa only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
      using ih (p := OpenTuring.ClassicalProof.Named.cI q p) proof.deduction

end OpenTuring.Calculus.CGB2.Named.ClosedContext
