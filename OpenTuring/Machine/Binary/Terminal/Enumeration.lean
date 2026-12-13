module
public import OpenTuring.Machine.Binary.Terminal.Transition
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

/-! Finite enumeration for quantification over all terminal tables. A terminal
row retains its own write and move, even when the successor is absent. -/
@[expose] public section
namespace OpenTuring.Machine.Binary.Terminal.TM

abbrev Rows (n : Nat) := Fin n → Bool → Bool × Bool × Option (Fin n)

def fromRows {n : Nat} (rows : Rows n) : TM n where
  trans q bit :=
    let (write,right,dest) := rows q bit
    ⟨write, if right then .right else .left, dest⟩

theorem fromRows_surjective (n : Nat) : Function.Surjective (fromRows (n := n)) := by
  intro M
  refine ⟨fun q b => let t := M.trans q b; (t.write, match t.dir with
      | .left => false
      | .right => true, t.next),?_⟩
  cases M with
  | mk f =>
    unfold fromRows
    congr 1
    funext q b
    dsimp only
    generalize f q b = t
    obtain ⟨w,d,s⟩ := t
    cases d <;> rfl

/-- A mathematical enumeration. Reason using coverage instead of expanding it. -/
noncomputable def tables (n : Nat) : List (TM n) :=
  ((Finset.univ : Finset (Rows n)).toList).map fromRows

@[simp] theorem mem_tables {n : Nat} (M : TM n) : M ∈ tables n := by
  obtain ⟨rows,rfl⟩ := fromRows_surjective n M
  exact List.mem_map.mpr ⟨rows,by simp,rfl⟩

end OpenTuring.Machine.Binary.Terminal.TM
