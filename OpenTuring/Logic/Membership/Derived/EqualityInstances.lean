module
public import OpenTuring.Logic.Membership.Renaming
public import OpenTuring.Logic.Membership.Equality
@[expose] public section
namespace OpenTuring.Logic.Membership

theorem nd_refl_instance {Γ : Context} (h : fixedRefl ∈ Γ) (a : Nat) :
    ND (.seq Γ (.eq a a)) := by
  exact ND.allE a (ND.ctx h)

theorem nd_eqElem_instance {Γ : Context} (h : fixedEqElem ∈ Γ) (a b c d : Nat) :
    ND (.seq Γ (.imp (.eq a c) (.imp (.eq b d) (.imp (.mem a b) (.mem c d))))) := by
  have ht := ND.allE d (ND.allE c (ND.allE b (ND.allE a (ND.ctx h))))
  simpa [fixedEqElem, subst, rename, lift, substMap] using ht

theorem nd_mem_container_eq {Γ : Context}
    (hr : fixedRefl ∈ Γ) (he : fixedEqElem ∈ Γ) (a h d : Nat) :
    ND (.seq Γ (.imp (.eq h d) (.imp (.mem a h) (.mem a d)))) := by
  have ht := nd_eqElem_instance he a h a d
  exact ND.ie ht (nd_refl_instance hr a)

theorem nd_mem_element_eq {Γ : Context}
    (hr : fixedRefl ∈ Γ) (he : fixedEqElem ∈ Γ) (h d a : Nat) :
    ND (.seq Γ (.imp (.mem h d) (.imp (.eq h a) (.mem a d)))) := by
  apply ND.ii
  apply ND.ii
  have ht := nd_eqElem_instance (Γ := .eq h a :: .mem h d :: Γ)
    (by simp [he]) h d a d
  exact ND.ie (ND.ie (ND.ie ht (ND.ctx (by simp)))
    (nd_refl_instance (by simp [hr]) d)) (ND.ctx (by simp))

end OpenTuring.Logic.Membership
