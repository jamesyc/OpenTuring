module
public import OpenTuring.Calculus.GuardedEquations.Search.RegisterLayout
@[expose] public section

namespace I3_276.Search
open OpenTuring.Equational.SearchProgram

/-- The concrete I3 machine assigns the generic search roles to its first eleven
registers. Its twelfth register is outside the search algorithm's footprint. -/
@[simp] def roleRegister : RegisterRole → Fin 12
  | .trialIndex => 0
  | .payload => 1
  | .goal => 2
  | .incumbent => 3
  | .guess => 4
  | .contextWord => 5
  | .dictionary => 6
  | .auxiliary => 7
  | .scratch => 8
  | .token => 9
  | .expected => 10

instance searchRegisterLayout : RegisterLayout (Fin 12) where
  register := roleRegister
  injective := by
    intro a b same
    cases a <;> cases b <;> simp [roleRegister] at same ⊢

@[simp] theorem assignedRegister (role : RegisterRole) :
    (RegisterLayout.register role : Fin 12) = roleRegister role := rfl

@[simp] theorem unassigned_iff (r : Fin 12) : Unassigned r ↔ r = 11 := by
  constructor
  · intro outside
    have h0 := outside .trialIndex
    have h1 := outside .payload
    have h2 := outside .goal
    have h3 := outside .incumbent
    have h4 := outside .guess
    have h5 := outside .contextWord
    have h6 := outside .dictionary
    have h7 := outside .auxiliary
    have h8 := outside .scratch
    have h9 := outside .token
    have h10 := outside .expected
    have : r.val = 11 := by
      simp only [assignedRegister,roleRegister,ne_eq,Fin.ext_iff] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      omega
    exact Fin.ext this
  · intro same
    subst r
    intro role
    cases role <;> decide

theorem clearedFrame_iff {V : Type} [OfNat V 0] (s : OpenTuring.Store V (Fin 12)) :
    ClearedFrame s ↔ s 11 = 0 := by
  constructor
  · intro frame
    exact frame 11 ((unassigned_iff 11).mpr rfl)
  · intro empty r outside
    rw [unassigned_iff] at outside
    simpa only [outside] using empty

end I3_276.Search
