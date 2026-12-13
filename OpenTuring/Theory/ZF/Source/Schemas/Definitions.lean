module
public import OpenTuring.Logic.Membership.Renaming
public import OpenTuring.SetTheory.Axioms.Scope

open OpenTuring.SetTheory.Axioms

open OpenTuring.Logic.Membership
@[expose] public section
namespace OpenTuring.SetTheory.Representation
open OpenTuring.Logic.Membership

theorem bound_allPrefix (n m : Nat) (a : Formula) : Bound (allPrefix n a) m ↔ Bound a (m+n) := by
 induction n generalizing m with
 | zero => simp [allPrefix]
 | succ n ih => simpa [allPrefix, Bound, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (m+1)

/-- Typed counterparts of the exact guarded schema recognizers, not added ND rules. -/
def ClosedSeparation (a : Formula) := Bound a 0 ∧ ∃ phi n, Bound phi (n+1) ∧ a = separationSchema n phi
theorem separationSchema_recognized (n : Nat) (phi : Formula) (h : Bound phi (n+1)) :
 ClosedSeparation (separationSchema n phi) := ⟨separation_closed h, phi,n,h,rfl⟩
def liftN : Nat → (Nat → Nat) → (Nat → Nat)
 | 0, σ => σ
 | n+1, σ => lift (liftN n σ)

theorem liftN_comm (n : Nat) (σ : Nat → Nat) : liftN n (lift σ) = lift (liftN n σ) := by
 induction n <;> simp_all [liftN]

theorem rename_allPrefix (n : Nat) (a : Formula) (σ : Nat → Nat) :
 rename σ (allPrefix n a) = allPrefix n (rename (liftN n σ) a) := by
 induction n generalizing σ with
 | zero => rfl
 | succ n ih => simp [allPrefix, rename, ih, liftN, liftN_comm]

end OpenTuring.SetTheory.Representation
