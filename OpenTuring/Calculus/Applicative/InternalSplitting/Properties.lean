module
public import OpenTuring.Calculus.Applicative.InternalSplitting.Signature

/-! Arithmetic formulas for the positive-domain algebra properties.
These formulas expose exactly the scalar quantifiers used in internal
induction; the equivalences below recover the existing abstract library. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (s : NumericalSignature V)

def test (x y : V) : V := s.app (s.app s.tester (s.constant x)) y
def look (x y : V) : V := s.test (s.app x (s.argument y x)) (s.app y (s.argument y x))

@[definability] instance test_definable : 𝚺ᴬ₁-Function₂ s.test := by unfold test; definability
@[definability] instance look_definable : 𝚺ᴬ₁-Function₂ s.look := by unfold look test; definability

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem test_positive {x y : V} (hx : 0 < x) (hy : 0 < y) : 0 < s.test x y :=
  s.app_positive _ _ (s.app_positive _ _ s.tester_positive (s.constant_positive _ hx)) hy

def RawCongruence (R : V → V → Prop) : Prop :=
  (∀ x, 0 < x → R x x) ∧
  (∀ x y, 0 < x → 0 < y → R x y → R y x) ∧
  (∀ x y z, 0 < x → 0 < y → 0 < z → R x y → R y z → R x z) ∧
  ∀ f g x y, 0 < f → 0 < g → 0 < x → 0 < y →
    R f g → R x y → R (s.app f x) (s.app g y)

def RawLaws (R : V → V → Prop) : Prop :=
  (∀ x y, 0 < x → 0 < y → R (s.app (s.constant x) y) x) ∧
  (∀ x u v, 0 < x → 0 < u → 0 < v →
    R (s.app (s.app (s.app s.substitution u) v) x)
      (s.app (s.app u (s.constant x)) (s.app v x))) ∧
  (∀ x u, 0 < x → 0 < u → R (s.app (s.test x x) u) u) ∧
  ∀ x y u, 0 < x → 0 < y → 0 < u →
    R (s.app (s.look x y) (s.app u x)) (s.app (s.test x y) (s.app u y))

def RawProper (R : V → V → Prop) : Prop := ¬∀ x y, 0 < x → 0 < y → R x y

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem rawCongruence_iff (R : V → V → Prop) :
    s.RawCongruence R ↔ Splitting.Congruence s.positiveSignature (fun x y => R x.val y.val) := by
  constructor
  · rintro ⟨refl,symm,trans,application⟩
    exact ⟨fun x => refl x.val x.property,
      fun {x y} h => symm _ _ x.property y.property h,
      fun {x y z} h k => trans _ _ _ x.property y.property z.property h k,
      fun {f g x y} h k => application _ _ _ _ f.property g.property x.property y.property h k⟩
  · intro h
    exact ⟨fun x hx => h.refl ⟨x,hx⟩,
      fun x y hx hy r => h.sym (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) r,
      fun x y z hx hy hz r t => h.tr (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) (z := ⟨z,hz⟩) r t,
      fun f g x y hf hg hx hy r t =>
        h.ap (x := ⟨f,hf⟩) (y := ⟨g,hg⟩) (u := ⟨x,hx⟩) (v := ⟨y,hy⟩) r t⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem rawLaws_iff (R : V → V → Prop) :
    s.RawLaws R ↔ Splitting.PositiveLaws s.positiveSignature (fun x y => R x.val y.val) := by
  constructor
  · rintro ⟨constant,substitution,diagonal,lens⟩
    exact ⟨fun x y => constant _ _ x.property y.property,
      fun x u v => substitution _ _ _ x.property u.property v.property,
      fun x u => diagonal _ _ x.property u.property,
      fun x y u => lens _ _ _ x.property y.property u.property⟩
  · intro h
    exact ⟨fun x y hx hy => h.k ⟨x,hx⟩ ⟨y,hy⟩,
      fun x u v hx hu hv => h.b ⟨x,hx⟩ ⟨u,hu⟩ ⟨v,hv⟩,
      fun x u hx hu => h.diag ⟨x,hx⟩ ⟨u,hu⟩,
      fun x y u hx hy hu => h.lens ⟨x,hx⟩ ⟨y,hy⟩ ⟨u,hu⟩⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem rawProper_iff (R : V → V → Prop) :
    RawProper R ↔ Splitting.Proper (fun x y : Positive (V := V) => R x.val y.val) := by
  constructor
  · intro proper all
    exact proper (fun x y hx hy => all ⟨x,hx⟩ ⟨y,hy⟩)
  · intro proper all
    exact proper (fun x y => all _ _ x.property y.property)

variable {R : V → V → V → Prop} (defined : ℒₒᵣ-relation₃ R)
include defined

theorem rawCongruence_definable : ℒₒᵣ-predicate (fun code => s.RawCongruence (R code)) := by
  let := defined
  unfold RawCongruence
  definability

theorem rawLaws_definable : ℒₒᵣ-predicate (fun code => s.RawLaws (R code)) := by
  let := defined
  unfold RawLaws look test
  definability

theorem rawProper_definable : ℒₒᵣ-predicate (fun code => RawProper (R code)) := by
  let := defined
  unfold RawProper
  definability

end OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature
