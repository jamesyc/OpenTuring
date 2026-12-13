module
public import OpenTuring.Logic.Membership.Derived.EqualityInstances
@[expose] public section
namespace OpenTuring.Logic.Membership

@[simp] theorem shift_fixedRefl : shift fixedRefl = fixedRefl := rfl
@[simp] theorem shift_fixedEqElem : shift fixedEqElem = fixedEqElem := rfl
@[simp] theorem shift_fixedSym : shift fixedSym = fixedSym := rfl

theorem shifted_member {a : Formula} {Γ : Context} (ha : a ∈ Γ) (h : shift a = a) : a ∈ shiftContext Γ := by
 exact List.mem_map.mpr ⟨a,ha,h⟩

theorem nd_sym_instance {Γ : Context} (h : fixedSym ∈ Γ) (a b : Nat) :
 ND (.seq Γ (.imp (.eq a b) (.eq b a))) := by
 have ht := ND.allE b (ND.allE a (ND.ctx h))
 simpa [fixedSym, subst, rename, lift, substMap] using ht

theorem nd_shift {Γ : Context} {a : Formula} (h : ND (.seq Γ a)) :
 ND (.seq (shiftContext Γ) (shift a)) := h.rename Nat.succ

end OpenTuring.Logic.Membership
