module

public import OpenTuring.Arithmetic.Model.Iteration
public import OpenTuring.Arithmetic.BetaTraces.Invariant

/-! Deterministic internal iterations with stationary final values. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model.Iteration

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
variable {f : A → A} (df : DefinableFun1 A f)
include hPA df

omit df in
theorem prepend {length first last : A} (ran : Iterates f length (f first) last) :
    Iterates f (succA A length) first last := by
  have edge : Iterates f (ofNatA A 1) first (f first) := BetaTraces.single hPA rfl
  simpa only [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA] using
    trans hPA edge ran

theorem tail {length first last : A} (ran : Iterates f (succA A length) first last) :
    Iterates f length (f first) last := by
  obtain ⟨result, rest⟩ := total hPA df length (f first)
  have same := unique hPA ran (prepend hPA rest)
  exact same.symm ▸ rest

theorem stationary {value : A} (fixed : f value = value) (length : A) :
    Iterates f length value value := by
  obtain ⟨last, a, b, trace⟩ := total hPA df length value
  have same : last = value := BetaTraces.invariant hPA (R := fun x y => y = f x)
    (P := fun x => x = value)
    ((FiniteDefinableFunction.proj 0).eq (.const value))
    (fun eq edge => by rw [edge, eq, fixed]) rfl trace
  subst last
  exact ⟨a, b, trace⟩

/-- Internal stopping times may differ, but stationary endpoints agree. -/
theorem fixed_unique {n m first last₁ last₂ : A}
    (before : Iterates f n first last₁) (after : Iterates f m first last₂)
    (fixed₁ : f last₁ = last₁) (fixed₂ : f last₂ = last₂) : last₁ = last₂ := by
  rcases pa_le_total hPA n m with ⟨rest, equal⟩ | ⟨rest, equal⟩
  · have extended := trans hPA before (stationary hPA df fixed₁ rest)
    rw [equal] at extended
    exact unique hPA extended after
  · have extended := trans hPA after (stationary hPA df fixed₂ rest)
    rw [equal] at extended
    exact unique hPA before extended

end OpenTuring.Arithmetic.Model.Iteration
