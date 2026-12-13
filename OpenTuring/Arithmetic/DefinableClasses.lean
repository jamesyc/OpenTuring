module
public import OpenTuring.Arithmetic.HistoryDomain

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring

namespace OpenTuring.Logic.FirstOrder.Expanded.OmegaDomain

open OpenTuring.SquareRepresentation OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} {E G : V → V → Prop}
variable {base : Prop} [GuardedArithmeticBase E base]
variable {L : GuardedArithmeticModel E G base} {inhabited : Nonempty V} (D : OmegaDomain L inhabited)

local notation "K" => (L.squareContext inhabited)
local notation "W" => D.Points
local instance : (W)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := D.models_peano

theorem unary_arithmetic_class (p : ArithmeticSemisentence 1) (holds : W → Prop)
    (interpret : ∀ i : W, p.Evalb ![i] ↔ holds i) :
    Binary E G (fun x (_ : V) => ∃ h : E x D.omega, holds ⟨x,h⟩) := by
  let form : Formula V := .and (.mem (.variable 0) (.named D.omega))
    (translateFormula p (.named D.omega) (fun _ => .variable 0) Empty.elim)
  have scope : Bound form 2 :=
    ⟨⟨Nat.zero_lt_succ _,trivial⟩,translateFormula_scope _ trivial
      (fun _ => Nat.zero_lt_succ _) (fun x => x.elim)⟩
  refine ⟨form,scope,fun env => ?_⟩
  have interpretation (hi : E (env 0) D.omega) :
      eval E G id (translateFormula p (.named D.omega) (fun _ => .variable 0) Empty.elim) env ↔
        holds ⟨env 0,hi⟩ :=
    (translateFormula_eval D _ _ _ _ _ (![(⟨env 0,hi⟩ : W)]) Empty.elim rfl
      (fun i => by have eq : i = 0 := Subsingleton.elim _ _; subst i; rfl) (fun x => x.elim)).trans
        (interpret _)
  exact ⟨fun ⟨hi,h⟩ => ⟨hi,(interpretation hi).mp h⟩,fun ⟨hi,h⟩ => ⟨hi,(interpretation hi).mpr h⟩⟩

/-- A binary arithmetic relation becomes a definable relation on the
original membership structure, with both arguments guarded by its own ω. -/
theorem binary_arithmetic_class (p : ArithmeticSemisentence 2) (holds : W → W → Prop)
    (interpret : ∀ i j : W, p.Evalb ![i,j] ↔ holds i j) :
    Binary E G (fun x y => ∃ hx : E x D.omega, ∃ hy : E y D.omega,
      holds ⟨x,hx⟩ ⟨y,hy⟩) := by
  let form : Formula V := .and (.mem (.variable 0) (.named D.omega))
    (.and (.mem (.variable 1) (.named D.omega))
      (translateFormula p (.named D.omega) (fun i => .variable i.val) Empty.elim))
  have scope : Bound form 2 :=
    ⟨⟨by change 0 < 2; decide,trivial⟩, ⟨⟨by change 1 < 2; decide,trivial⟩,
      translateFormula_scope _ trivial (fun i => i.isLt) (fun x => x.elim)⟩⟩
  refine ⟨form,scope,fun env => ?_⟩
  have interpretation (hi : E (env 0) D.omega) (hj : E (env 1) D.omega) :
      eval E G id (translateFormula p (.named D.omega) (fun i => .variable i.val) Empty.elim) env ↔
        holds ⟨env 0,hi⟩ ⟨env 1,hj⟩ :=
    (translateFormula_eval D _ _ _ _ _ ![⟨env 0,hi⟩,⟨env 1,hj⟩] Empty.elim rfl
      (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i)
      (fun x => x.elim)).trans (interpret _ _)
  exact ⟨fun ⟨hi,hj,h⟩ => ⟨hi,hj,(interpretation hi hj).mp h⟩,
    fun ⟨hi,hj,h⟩ => ⟨hi,hj,(interpretation hi hj).mpr h⟩⟩

end OpenTuring.Logic.FirstOrder.Expanded.OmegaDomain
