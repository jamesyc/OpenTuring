module
public import OpenTuring.Arithmetic.Model.PA.Coding

/-! Curried unary and binary notation for finite-arity arithmetic definability. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.FirstOrder

abbrev Definable1 (A : Type*) [L_arith.Structure A] (p : A → Prop) :=
  FiniteDefinable L_arith A (fun args : Fin 1 → A => p (args 0))

abbrev Definable2 (A : Type*) [L_arith.Structure A] (p : A → A → Prop) :=
  FiniteDefinable L_arith A (fun args : Fin 2 → A => p (args 0) (args 1))

abbrev DefinableFun1 (A : Type*) [L_arith.Structure A] (f : A → A) :=
  FiniteDefinableFunction L_arith A (fun args : Fin 1 → A => f (args 0))

abbrev DefinableFun2 (A : Type*) [L_arith.Structure A] (f : A → A → A) :=
  FiniteDefinableFunction L_arith A (fun args : Fin 2 → A => f (args 0) (args 1))

variable {A : Type*} [L_arith.Structure A]

namespace DefinableFun1

theorem beta (hPA : A ⊨ PA) (a b : A) : DefinableFun1 A (betaA A a b) :=
  pa_definable_beta hPA (.const a) (.const b) (.proj 0)

theorem id : DefinableFun1 A (fun x => x) := FiniteDefinableFunction.proj 0

theorem const (c : A) : DefinableFun1 A (fun _ => c) := FiniteDefinableFunction.const c

theorem succ : DefinableFun1 A (succA A) := definable_succ

theorem comp {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => f (g x)) :=
  FiniteDefinableFunction.comp hf hg

theorem app2 {g : A → A → A} {f₁ f₂ : A → A}
    (hg : DefinableFun2 A g) (hf₁ : DefinableFun1 A f₁) (hf₂ : DefinableFun1 A f₂) :
    DefinableFun1 A (fun x => g (f₁ x) (f₂ x)) :=
  FiniteDefinableFunction.app₂ hg hf₁ hf₂

theorem add_left (c : A) : DefinableFun1 A (fun x => addA A c x) :=
  app2 definable_add (const c) id

end DefinableFun1

namespace DefinableFun2

theorem fst : DefinableFun2 A (fun x _ => x) := FiniteDefinableFunction.proj 0

theorem snd : DefinableFun2 A (fun _ y => y) := FiniteDefinableFunction.proj 1

theorem const (c : A) : DefinableFun2 A (fun _ _ => c) := FiniteDefinableFunction.const c

theorem add : DefinableFun2 A (addA A) := definable_add

theorem mul : DefinableFun2 A (mulA A) := definable_mul

theorem comp_left {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun2 A (fun x _ => f x) :=
  FiniteDefinableFunction.comp hf fst

theorem comp_right {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun2 A (fun _ y => f y) :=
  FiniteDefinableFunction.comp hf snd

theorem app2 {g f₁ f₂ : A → A → A}
    (hg : DefinableFun2 A g) (hf₁ : DefinableFun2 A f₁) (hf₂ : DefinableFun2 A f₂) :
    DefinableFun2 A (fun x y => g (f₁ x y) (f₂ x y)) :=
  FiniteDefinableFunction.app₂ hg hf₁ hf₂

end DefinableFun2

namespace Definable2

theorem const (p : Prop) : Definable2 A (fun _ _ => p) := FiniteDefinable.const p

theorem equiv {p q : A → A → Prop} (h : ∀ x y, p x y ↔ q x y) (hq : Definable2 A q) :
    Definable2 A p :=
  FiniteDefinable.equiv (fun xs => h (xs 0) (xs 1)) hq

theorem of_left {p : A → Prop} (hp : Definable1 A p) : Definable2 A (fun x _ => p x) :=
  FiniteDefinable.comp hp DefinableFun2.fst

theorem of_right {p : A → Prop} (hp : Definable1 A p) : Definable2 A (fun _ y => p y) :=
  FiniteDefinable.comp hp DefinableFun2.snd

theorem le : Definable2 A (leA A) := definable_le

theorem lt : Definable2 A (ltA A) := definable_lt

theorem app2 {p : A → A → Prop} {f₁ f₂ : A → A → A}
    (hp : Definable2 A p) (hf₁ : DefinableFun2 A f₁) (hf₂ : DefinableFun2 A f₂) :
    Definable2 A (fun x y => p (f₁ x y) (f₂ x y)) :=
  FiniteDefinable.app₂ hp hf₁ hf₂

theorem eq_fun2 {f₁ f₂ : A → A → A}
    (hf₁ : DefinableFun2 A f₁) (hf₂ : DefinableFun2 A f₂) :
    Definable2 A (fun x y => f₁ x y = f₂ x y) :=
  FiniteDefinableFunction.eq hf₁ hf₂

theorem of_pair (hPA : A ⊨ PA) {p : A → A → Prop}
    (h : Definable1 A (fun z => p (cFstA A z) (cSndA A z))) : Definable2 A p :=
  have composed : Definable2 A (fun x y => p (cFstA A (cPairA A x y)) (cSndA A (cPairA A x y))) :=
    FiniteDefinable.comp (P := fun z => p (cFstA A z) (cSndA A z)) h
      (pa_definableFun2_cPair hPA)
  equiv (fun x y => by simp [cFstA, cSndA, pa_cUnpair_cPair hPA]) composed

end Definable2

namespace Definable1

/-- Induct directly from a unary definability witness, inferring its predicate. -/
theorem induction (hPA : A ⊨ PA) {P : A → Prop} (defined : Definable1 A P)
    (zero : P (zeroA A)) (step : ∀ x, P x → P (succA A x)) : ∀ x, P x :=
  pa_induction hPA (P := P) defined zero step

theorem const (p : Prop) : Definable1 A (fun _ => p) := FiniteDefinable.const p

theorem equiv {p q : A → Prop} (h : ∀ x, p x ↔ q x) (hq : Definable1 A q) :
    Definable1 A p :=
  FiniteDefinable.equiv (fun xs => h (xs 0)) hq

theorem ex {r : A → A → Prop} (hr : Definable2 A r) :
    Definable1 A (fun x => ∃ y, r x y) :=
  FiniteDefinable.ex (R := fun xs y => r (xs 0) y) hr

theorem all {r : A → A → Prop} (hr : Definable2 A r) :
    Definable1 A (fun x => ∀ y, r x y) :=
  FiniteDefinable.all (R := fun xs y => r (xs 0) y) hr

theorem comp_fun {p : A → Prop} {f : A → A} (hp : Definable1 A p) (hf : DefinableFun1 A f) :
    Definable1 A (fun x => p (f x)) :=
  FiniteDefinable.comp hp hf

theorem comp2 {p : A → A → Prop} {f g : A → A}
    (hp : Definable2 A p) (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => p (f x) (g x)) :=
  FiniteDefinable.app₂ hp hf hg

theorem eq_funs {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => f x = g x) :=
  FiniteDefinableFunction.eq hf hg

theorem eq_const_right {f : A → A} {c : A} (hf : DefinableFun1 A f) :
    Definable1 A (fun x => f x = c) :=
  eq_funs hf (DefinableFun1.const c)

theorem le_funs {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => leA A (f x) (g x)) :=
  comp2 Definable2.le hf hg

theorem ex_pair (hPA : A ⊨ PA) {p : A → A → A → Prop}
    (h : Definable1 A (fun z => p (cFstA A z) (cFstA A (cSndA A z)) (cSndA A (cSndA A z)))) :
    Definable1 A (fun x => ∃ y z, p x y z) := by
  apply equiv _ (ex (Definable2.of_pair hPA (p := fun x w => p x (cFstA A w) (cSndA A w)) h))
  intro x
  constructor
  · rintro ⟨y, z, holds⟩
    exact ⟨cPairA A y z, by simpa [cFstA, cSndA, pa_cUnpair_cPair hPA] using holds⟩
  · rintro ⟨w, holds⟩
    exact ⟨cFstA A w, cSndA A w, holds⟩

end Definable1

end OpenTuring.Arithmetic.Model
