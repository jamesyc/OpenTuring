module
public import OpenTuring.FirstOrder.MembershipElementarity
public import Foundation.FirstOrder.SetTheory.Recursion.Seq
public import OpenTuring.FirstOrder.MembershipFragment

public section

namespace OpenTuring.SetTheory.SetTheoryMap

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval)

variable {M : Type} [SetStructure M] {j : M → M}

theorem preserves (elementary : Elementary (· ∈ ·) j) {n : Nat}
    (φ : SetTheorySemisentence n) (e : Fin n → M) :
    φ.Evalb e ↔ φ.Evalb (j ∘ e) := by
  have reads (v : Fin n → M) : (lower φ id Empty.elim).eval (· ∈ ·) v ↔ φ.Evalb v := by
    simpa only [Semiformula.Evalb.eq_1, Function.comp_id, Empty.eq_elim] using
      lower_eval (V := M) φ id Empty.elim v
  exact (reads e).symm.trans ((elementary _ e).trans (reads (j ∘ e)))

theorem relation (elementary : Elementary (· ∈ ·) j) {n : Nat} {R : (Fin n → M) → Prop}
    {φ : SetTheorySemisentence n} (defined : Defined R φ) (e : Fin n → M) :
    R e ↔ R (j ∘ e) :=
  (defined.iff e).symm.trans ((preserves elementary φ e).trans (defined.iff (j ∘ e)))

theorem preservesFunction (elementary : Elementary (· ∈ ·) j) {n : Nat} {F : (Fin n → M) → M}
    {φ : SetTheorySemisentence (n + 1)} (defined : DefinedFunction F φ) (e : Fin n → M) :
    j (F e) = F (j ∘ e) := by
  let v : Fin (n + 1) → M := F e :> e
  have before : v 0 = F (v ·.succ) := rfl
  have after := (relation elementary defined v).mp before
  exact after

theorem sequence [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭] (elementary : Elementary (· ∈ ·) j)
    {f : M} (source : Seq f) (length : j (lh f) = lh f) (slots : ∀ i ∈ lh f, j i = i) :
    Seq (j f) ∧ lh (j f) = lh f ∧ ∀ i ∈ lh f, znth (j f) i = j (znth f i) := by
  have image : Seq (j f) := (relation elementary seq.defined ![f]).mp source
  have mapsLength := preservesFunction elementary lh.defined ![f]
  change j (lh f) = lh (j f) at mapsLength
  refine ⟨image, mapsLength.symm.trans length, fun i hi => ?_⟩
  have nth := preservesFunction elementary znth.defined ![f, i]
  change j (znth f i) = znth (j f) (j i) at nth
  rw [slots i hi] at nth
  exact nth.symm

end OpenTuring.SetTheory.SetTheoryMap
