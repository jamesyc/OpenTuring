module
public import Mathlib.SetTheory.ZFC.Basic

/-! Witness closure in the cumulative hierarchy. The host selects one
witness per nonempty fiber. No object-language Choice schema is needed. -/
@[expose] public section
namespace OpenTuring.SetTheory.Hulls

def Covers {V : Type u} (E R : V → V → Prop) (C x : V) : Prop :=
  (∃ y, R x y) → ∃ y, E y C ∧ R x y

private noncomputable def fiber (R : ZFSet.{0} → ZFSet.{0} → Prop) (x : ZFSet.{0}) : ZFSet.{0} := by
  classical
  exact if h : ∃ y, R x y then {h.choose} else ∅

private theorem fiber_sound {R : ZFSet.{0} → ZFSet.{0} → Prop} {x y : ZFSet.{0}} (h : y ∈ fiber R x) : R x y := by
  classical
  unfold fiber at h
  split at h
  next he =>
    rw [ZFSet.mem_singleton] at h
    exact h ▸ he.choose_spec
  next => exact (ZFSet.notMem_empty _ h).elim

private theorem fiber_complete {R : ZFSet.{0} → ZFSet.{0} → Prop} {x : ZFSet.{0}} (h : ∃ y, R x y) :
    ∃ y ∈ fiber R x, R x y := by
  classical
  exact ⟨h.choose, by simp [fiber, h], h.choose_spec⟩

private noncomputable def stages (next : ZFSet.{0} → ZFSet.{0}) (R : ZFSet.{0} → ZFSet.{0} → Prop) (seed : ZFSet.{0}) : Nat → ZFSet.{0}
  | 0 => fiber R seed
  | n + 1 => ZFSet.iUnion fun z : stages next R seed n =>
      ZFSet.iUnion fun u : next z.val => fiber R u.val

/-- Close under any set of requests assigned to each new witness.
The request set can overapproximate a varying subset test. -/
theorem witnessHullFor (next : ZFSet.{0} → ZFSet.{0})
    (R : ZFSet.{0} → ZFSet.{0} → Prop) (seed : ZFSet.{0}) :
    ∃ C : ZFSet.{0}, Covers (fun x y => x ∈ y) R C seed ∧
      ∀ z ∈ C, (∃ p, R p z) ∧ ∀ x ∈ next z, Covers (fun u v => u ∈ v) R C x := by
  let C := ZFSet.iUnion (stages next R seed)
  refine ⟨C, ?_, ?_⟩
  · intro h
    obtain ⟨y, hy, hR⟩ := fiber_complete h
    exact ⟨y, ZFSet.mem_iUnion.mpr ⟨0, hy⟩, hR⟩
  · intro z hz
    obtain ⟨n, hn⟩ := ZFSet.mem_iUnion.mp hz
    constructor
    · cases n with
      | zero => exact ⟨seed, fiber_sound hn⟩
      | succ n =>
        obtain ⟨w, hw⟩ := ZFSet.mem_iUnion.mp hn
        obtain ⟨u, hu⟩ := ZFSet.mem_iUnion.mp hw
        exact ⟨u.val, fiber_sound hu⟩
    · intro x hx h
      obtain ⟨y, hy, hR⟩ := fiber_complete h
      refine ⟨y, ZFSet.mem_iUnion.mpr ⟨n+1, ?_⟩, hR⟩
      apply ZFSet.mem_iUnion.mpr
      exact ⟨⟨z, hn⟩, ZFSet.mem_iUnion.mpr ⟨⟨x, hx⟩, hy⟩⟩

end OpenTuring.SetTheory.Hulls
