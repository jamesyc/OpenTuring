module
public import OpenTuring.Calculus.Applicative.Splitting

/-! Quotient of a split applicative congruence.

Adapted from `predecessor/lean/RisingQuot.lean` at commit
0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b; see OpenTuring/NOTICE.md.
Application and constants
descend by proved congruence. The separating-argument operation uses selected
representatives and is not asserted congruent. This is an external quotient
construction, not an internal finite-satisfaction transformation.
-/
@[expose] public section
universe u
namespace OpenTuring.Calculus.Applicative.Splitting
namespace Congruence
variable {A : Type u} {s : Signature A} {R : A → A → Prop}
variable (c : Congruence s R) (e : PositiveLaws s R)
def setoid : Setoid A :=
  ⟨R, ⟨c.refl,fun p => c.sym p,fun p q => c.tr p q⟩⟩
abbrev Space := Quotient c.setoid
def inj (x : A) : c.Space := Quotient.mk c.setoid x
theorem representative (x : c.Space) : ∃ y, c.inj y = x :=
 Quotient.inductionOn x (fun y => ⟨y,rfl⟩)
noncomputable def rep (x : c.Space) := Classical.choose (c.representative x)
theorem repEq (x : c.Space) : c.inj (c.rep x) = x :=
 Classical.choose_spec (c.representative x)
theorem image {x y : A} (h : R x y) : c.inj x = c.inj y :=
 Quotient.sound (s:=c.setoid) h
include e in
theorem imageK (x y : A) (h : R x y) : c.inj (s.constant x) = c.inj (s.constant y) :=
 c.image (constant_congr c e h)
noncomputable def model := (⟨c.inj s.tester,
 Quotient.lift (s:=c.setoid) (fun x => c.inj (s.constant x)) (c.imageK e),
 c.inj s.substitution,
 Quotient.lift₂ (s₁:=c.setoid) (s₂:=c.setoid) (fun a b => c.inj (s.app a b))
   (fun _ _ _ _ p q => c.image (c.ap p q)),
 fun x y => c.inj (s.argument (c.rep x) (c.rep y))⟩ : Signature c.Space)
theorem pass : PositiveLaws (c.model e) Eq where
 k x y := Quotient.inductionOn₂ x y (fun a b => c.image (e.k a b))
 b x u v := Quotient.inductionOn₃ x u v (fun a b d => c.image (e.b a b d))
 diag x y := Quotient.inductionOn₂ x y (fun a b => c.image (e.diag a b))
 lens x y u := by
   let t := c.model e
   let w := t.argument y x
   have g := c.image (e.lens (c.rep x) (c.rep y) (c.rep u))
   change t.app (T t (t.app (c.inj (c.rep x)) w) (t.app (c.inj (c.rep y)) w))
     (t.app (c.inj (c.rep u)) (c.inj (c.rep x))) =
     t.app (T t (c.inj (c.rep x)) (c.inj (c.rep y))) (t.app (c.inj (c.rep u)) (c.inj (c.rep y))) at g
   rw [c.repEq,c.repEq,c.repEq] at g
   exact g
theorem split (z : ∀ a b, Split s R a b) : Total (c.model e) := by
 intro x y
 refine Quotient.inductionOn₂ x y ?_
 intro a b
 rcases z a b with h|h
 · exact Or.inl (c.image h)
 · right
   intro u v
   exact Quotient.inductionOn₂ u v (fun m n => c.image (h m n))
theorem nontrivial (h : ¬R (eye s) (K s (eye s))) :
 eye (c.model e) ≠ K (c.model e) (eye (c.model e)) := by
 intro g
 exact h (Quotient.exact (s:=c.setoid) (a:=eye s) (b:=K s (eye s)) g)

theorem calibrated (h : ¬R (eye s) (K s (eye s))) (z : ∀ a b, Split s R a b) :
 let t := c.model e
 let a := eye t
 let b := K t a
 let w := W t a b
 (∀ x y, x ≠ y → t.app (t.app w (K t x)) y = T t a a) ∧
 (∀ x, t.app (t.app w (K t x)) x ≠ T t a a) :=
 weak (c.pass e) (c.split e z) _ _ (c.nontrivial e h)
end Congruence
end OpenTuring.Calculus.Applicative.Splitting
