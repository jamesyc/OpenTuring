module
public import I3_276.Search.RowControl
public import I3_276.Proof.ModelTrialInput
@[expose] public section

open OpenTuring
namespace I3_276.ModelSearch
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed
open I3_276.Search.RowPaths (Value Registers Gate gates routeGates levels gatesForSelector)
open Enumeration (Choice RouteStep SelectorTree referenceTree selectorDepth selectReference)
open OpenTuring.Arithmetic.Machine.SourceWords OpenTuring.Arithmetic.Machine.SourceCantor
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def suffix : Nat → M → M
  | 0,w => w
  | n+1,w => decodeRight (suffix n w)

noncomputable def value (rests : Fin 4 → M) (stream initial : M) : Value → M
  | .zero => 0
  | .initial => initial
  | .field n => decodeLeft (suffix n stream)
  | .after i => rests i
  | .pred v => value rests stream initial v - 1

def holds (rests : Fin 4 → M) (stream init : M) (h : Gate) : Prop :=
  if h.1 then value rests stream init h.2 ≠ 0 else value rests stream init h.2 = 0

private theorem split4 (x : M) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ ∃ y, x = y+1+1+1+1 := by
  rcases zero_or_succ x with h|⟨a,rfl⟩
  · exact Or.inl h
  rcases zero_or_succ a with rfl|⟨b,rfl⟩
  · exact Or.inr (Or.inl (zero_add _))
  rcases zero_or_succ b with rfl|⟨c,rfl⟩
  · exact Or.inr (Or.inr (Or.inl (by norm_num)))
  rcases zero_or_succ c with rfl|⟨d,rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,rfl⟩)))

theorem select_gates (rests : Fin 4 → M) (stream init : M) :
    let (c,tail) := Physical.select (rests 0) stream
    (∀ z ∈ gates c, holds rests stream init z) ∧ suffix (levels c) stream = tail := by
  classical
  let a := decodeLeft stream
  let b := decodeLeft (decodeRight stream)
  let c := decodeLeft (decodeRight (decodeRight stream))
  have zz (y : M) : y+1+1 ≠ 1 := by
    intro h
    have hx : y+1 = 0 := add_right_cancel (show (y+1)+1 = 0+1 by simpa using h)
    exact Arithmetic.succ_ne_zero y hx
  have z2 (y : M) : y+1+1+1 ≠ 2 := by
    intro h
    exact zz y (add_right_cancel (show y+1+1+1 = 1+1 by norm_num at *; exact h))
  have z3 (y : M) : y+1+1+1+1 ≠ 3 := by
    intro h
    exact z2 y (add_right_cancel (show y+1+1+1+1 = 2+1 by norm_num at *; exact h))
  rcases split4 a with ha|ha|ha|ha|⟨v,ha⟩ <;>
    rcases zero_or_succ b with hb|⟨j,hb⟩
  all_goals try (rcases zero_or_succ j with rfl|⟨j,rfl⟩)
  all_goals by_cases hc : c = 0 <;> by_cases hd : rests 0 = 0 <;>
    simp only [a,b,c] at ha hb hc
  all_goals simp [Physical.select,selectReference,Except.toOption,referenceTree,selectorDepth,OpenTuring.Compiler.Source.selectArm,ha,hb,hc,hd,
      gates,routeGates,levels,Choice.prefixPath,Choice.route,RouteStep.digit,List.filterMap,gatesForSelector,List.range_succ,Nat.repeat,
      suffix,holds,value,zz,z2,z3] <;> norm_num <;> first | decide | exact_mod_cast (show (2 : Nat) < 3 by decide)

end I3_276.ModelSearch
