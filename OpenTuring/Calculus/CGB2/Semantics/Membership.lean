module
public import OpenTuring.Calculus.CGB2.Primitive
public import OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Primitive
namespace Formula

/-- Decode named primitive syntax into ordinary membership syntax. The native
`E` atom is interpreted as inequality, as in the canonical semantics. -/
def toMembership (p : Formula) (labels : Nat → Nat := id) : OpenTuring.Logic.Membership.Formula :=
  match p with
  | .F => .bot
  | .I p q => .imp (p.toMembership labels) (q.toMembership labels)
  | .Q x p => .all (p.toMembership (fun i => if i = x then 0 else labels i + 1))
  | .N x y => OpenTuring.Logic.Membership.Neg (.mem (labels x) (labels y))
  | .E x y => OpenTuring.Logic.Membership.Neg (.eq (labels x) (labels y))

theorem toMembership_bound (p : Formula) (labels : Nat → Nat) (n : Nat)
    (bounded : ∀ i ∈ p.free, labels i < n) : OpenTuring.Logic.Membership.Bound (p.toMembership labels) n := by
  induction p generalizing labels n with
  | F => trivial
  | N x y | E x y =>
    exact ⟨⟨bounded x (by simp [free]), bounded y (by simp [free])⟩, trivial⟩
  | I p q hp hq =>
    exact ⟨hp _ _ (fun i hi => bounded i (by simp [free, hi])),
      hq _ _ (fun i hi => bounded i (by simp [free, hi]))⟩
  | Q x p ih =>
    apply ih
    intro i hi
    by_cases h : i = x
    · simp [h]
    · have := bounded i (List.mem_filter.mpr ⟨hi, by simp [h]⟩)
      simpa only [h, ite_false, Nat.add_lt_add_iff_right] using this

theorem toMembership_closed {p : Formula} (closed : p.free = []) :
    OpenTuring.Logic.Membership.Closed (p.toMembership labels) :=
  toMembership_bound p labels 0 (fun i hi => by simp [closed] at hi)

/-- Variable shadowing and all occurrence orientations are preserved by the
translation; no assumptions on the membership relation are required. -/
theorem eval_toMembership {V : Type u} (mem : V → V → Prop) (p : Formula)
    (labels : Nat → Nat) (s : Nat → V) :
    OpenTuring.Logic.Membership.eval mem (p.toMembership labels) s ↔
      p.eval mem (fun x y => x ≠ y) (s ∘ labels) := by
  induction p generalizing labels s with
  | F | N | E => rfl
  | I p q hp hq => exact imp_congr (hp labels s) (hq labels s)
  | Q x p ih =>
    apply forall_congr'
    intro v
    have env : (OpenTuring.Logic.Membership.pushValue s v ∘ (fun i => if i = x then 0 else labels i + 1)) =
        OpenTuring.Store.set (s ∘ labels) x v := by
      funext i
      by_cases h : i = x <;> simp [OpenTuring.Store.set, OpenTuring.Logic.Membership.pushValue, h]
    exact (ih _ _).trans (env ▸ Iff.rfl)

end Formula
end OpenTuring.Calculus.CGB2.Primitive
