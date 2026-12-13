module
public import Std

/-! Register stores and point updates, shared by structured and native programs. -/
@[expose] public section
namespace OpenTuring
universe u v w

/-- A register file over an explicit register domain and value type. -/
abbrev Store (V : Type u) (Reg : Type v) := Reg → V

def Store.set {V : Type u} {Reg : Type v} [DecidableEq Reg] (s : Store V Reg) (r : Reg) (v : V) : Store V Reg :=
  fun i => if i = r then v else s i

@[simp] theorem Store.get_set {V : Type u} {Reg : Type v} [DecidableEq Reg] (s : Store V Reg) (r : Reg) (v : V) : s.set r v r = v := by
  simp [Store.set]

@[simp] theorem Store.get_set_other {V : Type u} {Reg : Type v} [DecidableEq Reg] (s : Store V Reg) (r i : Reg) (v : V) (different : i ≠ r) :
    s.set r v i = s i := by
  simp [Store.set, different]

namespace Store

/-- Restrict a store along a caller-selected placement of register names. -/
def project {V : Type u} {R : Type v} {S : Type w}
    (allocate : R → S) (registers : Store V S) : Store V R := registers ∘ allocate

theorem set_set {V : Type u} {Reg : Type v} [DecidableEq Reg] (s : Store V Reg) (r : Reg) (a b : V) : (s.set r a).set r b = s.set r b := by
  funext i
  by_cases h : i = r <;> simp [set, h]

theorem set_comm {V : Type u} {Reg : Type v} [DecidableEq Reg] (s : Store V Reg) {a b : Reg} (h : a ≠ b) (x y : V) :
    (s.set a x).set b y = (s.set b y).set a x := by
  funext i
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [set]

theorem set_same {V : Type u} {Reg : Type v} [DecidableEq Reg] (s : Store V Reg) (r : Reg) : s.set r (s r) = s := by
  funext i
  by_cases h : i = r <;> simp [set, h]

theorem set_shadow {V : Type u} {Reg : Type v} [DecidableEq Reg]
    (s : Store V Reg) (i j : Reg) (x y z : V) :
    ((s.set i x).set j y).set i z = (s.set j y).set i z := by
  funext k
  by_cases h : k = i
  · subst k; simp [set]
  · simp [set, h]

/-- Transport an update through any reindexing that reflects the selected key. -/
theorem set_comp {V : Type u} {Reg : Type v} {Index : Type w}
    [DecidableEq Reg] [DecidableEq Index] (s : Store V Reg) (f : Index → Reg)
    (a : Reg) (b : Index) (value : V) (same : ∀ i, f i = a ↔ i = b) :
    (s.set a value) ∘ f = Store.set (s ∘ f) b value := by
  funext i
  change (if f i = a then value else s (f i)) = if i = b then value else s (f i)
  simp only [same i]

end Store

end OpenTuring
