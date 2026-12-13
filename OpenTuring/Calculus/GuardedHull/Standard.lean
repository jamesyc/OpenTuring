module
public import OpenTuring.Calculus.GuardedHull
public import OpenTuring.Calculus.GuardedHull.Native

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull
open OpenTuring.Internal
noncomputable section

theorem native_cI : (cI (V := Nat)) = Native.cI := by
  funext a b
  unfold cI Native.cI
  rw [cantor_nat]
  rfl

theorem native_cQ : (cQ (V := Nat)) = Native.cQ := by
  unfold cQ
  simp only [native_cI]
  rfl

theorem native_cM : (cM (V := Nat)) = Native.cM := by
  unfold cM
  simp only [native_cI]
  rfl

theorem native_cE : (cE (V := Nat)) = Native.cE := by
  unfold cE
  simp only [native_cI]
  rfl

theorem native_cAxA7 : (cAxA7 (V := Nat)) = Native.cAxA7 := by
  unfold cAxA7
  simp only [native_cI]
  rfl

theorem native_distribution : (distribution (V := Nat)) = Native.distribution := by
  unfold distribution
  simp only [native_cI, native_cQ]
  rfl

theorem native_congruence : (congruence (V := Nat)) = Native.congruence := by
  unfold congruence
  simp only [native_cI, native_cM, native_cE]
  rfl

theorem native_vacuity : (vacuity (V := Nat)) = Native.vacuity := by
  unfold vacuity
  simp only [native_cI, native_cQ, native_cM]
  rfl

theorem native_cover : (cover (V := Nat)) = Native.cover := by
  unfold cover
  simp only [native_cI, native_cQ, native_cM]
  rfl

theorem native_core : (core (V := Nat)) = Native.core := by
  unfold core
  simp only [native_cI, native_cQ, native_cM, native_cE]
  rfl

theorem native_gate : (gate (V := Nat)) = Native.gate := by
  unfold gate
  simp only [native_cI, native_cQ, native_cM, native_cE]
  rfl

theorem native_bundled : (bundled (V := Nat)) = Native.bundled := by
  unfold bundled
  simp only [native_cI, native_cQ, native_cM, native_cE]
  rfl

end

end OpenTuring.Calculus.GuardedHull
