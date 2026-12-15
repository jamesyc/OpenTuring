module

public import OpenTuring.RegisterMachine.ModelReflection
public import OpenTuring.Arithmetic.RegisterHalting
public import OpenTuring.RegisterMachine.Macros

/-! Register macros over arbitrary models of PA.

The continuation relation concerns the model's own coded halting histories,
including histories of nonstandard length. Primitive transitions preserve
halting in both directions. Macro induction is applied only after constructing
an arithmetic definability witness for its complete invariant.
-/

@[expose] public section
namespace OpenTuring.RegisterMachine.ModelMacros

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.RegisterMachine.ModelTransfer

variable {A : Type} [L_arith.Structure A] {R P : Nat}
variable {program : Program (Fin R) (Fin P)}

/-- An actual internally coded execution, together with both directions of
halting transport. The trace length is an element of the arithmetic model. -/
structure Continuation (program : Program (Fin R) (Fin P))
    (start finish : ArithRMState A R P) : Prop where
  reaches : ∃ n a b, ArithRMReaches A program n a b start finish
  halting : ArithRMHalts A program start ↔ ArithRMHalts A program finish

namespace Continuation

theorem refl (hPA : A ⊨ PA) (s : ArithRMState A R P) : Continuation program s s := by
  obtain ⟨a, b, trace⟩ := OpenTuring.Arithmetic.BetaTraces.refl
    (R := ArithRMStepCode A program) hPA (encodeRMStateA A s)
  exact ⟨⟨zeroA A, a, b, trace⟩, Iff.rfl⟩

theorem mp {s t : ArithRMState A R P} (ran : Continuation program s t) :
    ArithRMHalts A program s → ArithRMHalts A program t := ran.halting.mp

theorem mpr {s t : ArithRMState A R P} (ran : Continuation program s t) :
    ArithRMHalts A program t → ArithRMHalts A program s := ran.halting.mpr

theorem trans {s t u : ArithRMState A R P}
    (first : Continuation program s t) (hPA : A ⊨ PA)
    (last : Continuation program t u) : Continuation program s u := by
  obtain ⟨n, a, b, firstTrace⟩ := first.reaches
  obtain ⟨m, c, d, lastTrace⟩ := last.reaches
  obtain ⟨e, f, joined⟩ := arithRMReaches_trans hPA program firstTrace lastTrace
  exact ⟨⟨addA A n m, e, f, joined⟩, Iff.trans first.halting last.halting⟩

theorem of_step (hPA : A ⊨ PA) {s t : ArithRMState A R P}
    (edge : ArithRMStep A program s t) : Continuation program s t := by
  obtain ⟨a, b, trace⟩ := arithRMStep_single_step hPA program edge
  exact ⟨⟨ofNatA A 1, a, b, trace⟩,
    arithRMHalts_of_step_bwd hPA program edge, arithRMHalts_of_step hPA program edge⟩

theorem inc (hPA : A ⊨ PA) {pc next : Fin P} {register : Fin R}
    (row : program pc = .inc register next) (regs : Fin R → A) :
    Continuation program ⟨pc, regs⟩
      ⟨next, Store.set regs register (succA A (regs register))⟩ :=
  of_step hPA (by simp only [ArithRMStep, row])

theorem zero (hPA : A ⊨ PA) {pc next positive : Fin P} {register : Fin R}
    (row : program pc = .decNZ register next positive) (regs : Fin R → A)
    (value : regs register = zeroA A) :
    Continuation program ⟨pc, regs⟩ ⟨next, regs⟩ :=
  of_step hPA (by simp only [ArithRMStep, row]; exact .inl ⟨value, trivial⟩)

theorem dec (hPA : A ⊨ PA) {pc next zero : Fin P} {register : Fin R}
    (row : program pc = .decNZ register zero next) (regs : Fin R → A)
    (value : A) (positive : regs register = succA A value) :
    Continuation program ⟨pc, regs⟩ ⟨next, Store.set regs register value⟩ :=
  of_step hPA (by simp only [ArithRMStep, row]; exact .inr ⟨value, positive, rfl⟩)

/-- Definability is required coordinate by coordinate at the register boundary. -/
theorem defined (hPA : A ⊨ PA) {n : Nat} (pc next : Fin P)
    (f g : (Fin n → A) → Fin R → A)
    (df : ∀ r, FiniteDefinableFunction L_arith A (fun xs => f xs r))
    (dg : ∀ r, FiniteDefinableFunction L_arith A (fun xs => g xs r)) :
    FiniteDefinable L_arith A
      (fun xs => Continuation program ⟨pc, f xs⟩ ⟨next, g xs⟩) := by
  have first := OpenTuring.Arithmetic.RegisterDefinability.halts hPA program pc f df
  have last := OpenTuring.Arithmetic.RegisterDefinability.halts hPA program next g dg
  have halting : FiniteDefinable L_arith A (fun xs =>
      ArithRMHalts A program ⟨pc, f xs⟩ ↔ ArithRMHalts A program ⟨next, g xs⟩) :=
    .equiv (fun _ => ⟨fun h => ⟨h.mp, h.mpr⟩, fun h => ⟨h.1, h.2⟩⟩)
    ((first.imp last).and (last.imp first))
  have firstCode := (pa_definableFun2_cPair hPA).app₂ (.const (ofNatA A pc.val))
    (OpenTuring.Arithmetic.RegisterDefinability.pack hPA df)
  have lastCode := (pa_definableFun2_cPair hPA).app₂ (.const (ofNatA A next.val))
    (OpenTuring.Arithmetic.RegisterDefinability.pack hPA dg)
  have reaches : FiniteDefinable L_arith A (fun xs =>
      ∃ n a b, ArithRMReaches A program n a b ⟨pc, f xs⟩ ⟨next, g xs⟩) := by
    refine .equiv (fun xs => ?_)
      ((ModelReachability.pa_definable2_arithRMReachesExists hPA program).app₂ firstCode lastCode)
    constructor
    · rintro ⟨n, a, b, trace⟩
      exact ⟨_, _, n, a, b, rfl, rfl, trace⟩
    · rintro ⟨s, t, n, a, b, source, target, trace⟩
      change encodeRMStateA A ⟨pc, f xs⟩ = encodeRMStateA A s at source
      change encodeRMStateA A ⟨next, g xs⟩ = encodeRMStateA A t at target
      rw [← pa_encodeRMState_inj hPA source, ← pa_encodeRMState_inj hPA target] at trace
      exact ⟨n, a, b, trace⟩
  exact .equiv (fun _ => ⟨fun h => ⟨h.reaches, h.halting⟩, fun h => ⟨h.1, h.2⟩⟩)
    (reaches.and halting)

end Continuation

/-- Two independently writable coordinates in a fixed model-valued register file. -/
structure TwoView (f : A → A → Fin R → A) (first second : Fin R) : Prop where
  get1 : ∀ x y, f x y first = x
  get2 : ∀ x y, f x y second = y
  put1 : ∀ x y z, Store.set (f x y) first z = f z y
  put2 : ∀ x y z, Store.set (f x y) second z = f x z

/-- Three independently writable coordinates in a fixed model-valued file. -/
structure ThreeView (f : A → A → A → Fin R → A)
    (first second third : Fin R) : Prop where
  get1 : ∀ x y z, f x y z first = x
  get2 : ∀ x y z, f x y z second = y
  get3 : ∀ x y z, f x y z third = z
  put1 : ∀ x y z v, Store.set (f x y z) first v = f v y z
  put2 : ∀ x y z v, Store.set (f x y z) second v = f x v z
  put3 : ∀ x y z v, Store.set (f x y z) third v = f x y v

theorem TwoView.defined {f : A → A → Fin R → A} {a b : Fin R}
    (view : TwoView f a b) {n : Nat} {x y : (Fin n → A) → A}
    (dx : FiniteDefinableFunction L_arith A x)
    (dy : FiniteDefinableFunction L_arith A y) :
    ∀ r, FiniteDefinableFunction L_arith A (fun xs => f (x xs) (y xs) r) := by
  have repr (x y : A) :
      Store.set (Store.set (f (zeroA A) (zeroA A)) a x) b y = f x y := by
    rw [view.put1, view.put2]
  have result := OpenTuring.Arithmetic.RegisterDefinability.update b
    (OpenTuring.Arithmetic.RegisterDefinability.update a (fun r => .const (f (zeroA A) (zeroA A) r)) dx) dy
  simpa only [repr] using result

theorem ThreeView.defined {f : A → A → A → Fin R → A} {a b c : Fin R}
    (view : ThreeView f a b c) {n : Nat} {x y z : (Fin n → A) → A}
    (dx : FiniteDefinableFunction L_arith A x)
    (dy : FiniteDefinableFunction L_arith A y)
    (dz : FiniteDefinableFunction L_arith A z) :
    ∀ r, FiniteDefinableFunction L_arith A (fun xs => f (x xs) (y xs) (z xs) r) := by
  have repr (x y z : A) : Store.set
      (Store.set (Store.set (f (zeroA A) (zeroA A) (zeroA A)) a x) b y) c z = f x y z := by
    rw [view.put1, view.put2, view.put3]
  have result := OpenTuring.Arithmetic.RegisterDefinability.update c
    (OpenTuring.Arithmetic.RegisterDefinability.update b
      (OpenTuring.Arithmetic.RegisterDefinability.update a (fun r => .const (f (zeroA A) (zeroA A) (zeroA A) r)) dx) dy) dz
  simpa only [repr] using result

variable (hPA : A ⊨ PA)
include hPA

/-- An unbounded countdown preserves internal halting in both directions. -/
theorem clear {register : Fin R} {test exit : Fin P}
    (row : program test = .decNZ register exit test)
    (f : A → Fin R → A) (get : ∀ x, f x register = x)
    (put : ∀ x y, Store.set (f x) register y = f y) (value : A) :
    Continuation program ⟨test, f value⟩ ⟨exit, f (zeroA A)⟩ := by
  have df : ∀ r, DefinableFun1 A (fun x => f x r) := by
    have rep (x : A) : Store.set (f (zeroA A)) register x = f x := put _ _
    simpa only [rep] using OpenTuring.Arithmetic.RegisterDefinability.update register
      (fun r => (FiniteDefinableFunction.const (f (zeroA A) r) :
        DefinableFun1 A (fun _ => f (zeroA A) r))) DefinableFun1.id
  refine Definable1.induction hPA
    (P := fun x => Continuation program ⟨test, f x⟩ ⟨exit, f (zeroA A)⟩)
    (Continuation.defined (program := program) hPA test exit (fun xs => f (xs 0))
      (fun _ => f (zeroA A)) df (fun r => .const _)) ?_ ?_ value
  · exact Continuation.zero hPA row _ (get _)
  · intro x ih
    refine (Continuation.dec hPA row _ x (get _)).trans hPA ?_
    rw [put]
    exact ih

/-- Transfer an arbitrary model element, with no standardness restriction. -/
theorem move {source target : Fin R} {test add exit : Fin P}
    (testRow : program test = .decNZ source exit add)
    (addRow : program add = .inc target test)
    (f : A → A → Fin R → A) (view : TwoView f source target) (x y : A) :
    Continuation program ⟨test, f x y⟩ ⟨exit, f (zeroA A) (addA A y x)⟩ := by
  have defined : Definable1 A (fun x => ∀ y,
      Continuation program ⟨test, f x y⟩ ⟨exit, f (zeroA A) (addA A y x)⟩) :=
    .all (Continuation.defined hPA test exit
      (fun xs => f (xs 0) (xs 1))
      (fun xs => f (zeroA A) (addA A (xs 1) (xs 0)))
      (view.defined (.proj 0) (.proj 1))
      (view.defined (.const _) (definable_add.app₂ (.proj 1) (.proj 0))))
  refine Definable1.induction hPA defined ?_ ?_ x y
  · intro y
    simpa only [(basicLaws_of_model hPA).add_zero] using
      Continuation.zero hPA testRow (f (zeroA A) y) (view.get1 ..)
  · intro x ih y
    refine (Continuation.dec hPA testRow _ x (view.get1 ..)).trans hPA ?_
    rw [view.put1]
    refine (Continuation.inc hPA addRow _).trans hPA ?_
    rw [view.get2, view.put2]
    simpa only [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ] using
      ih (succA A y)

/-- Transfer one model-valued register into two distinct destinations. -/
theorem copy {source first second : Fin R} {test addFirst addSecond exit : Fin P}
    (testRow : program test = .decNZ source exit addFirst)
    (firstRow : program addFirst = .inc first addSecond)
    (secondRow : program addSecond = .inc second test)
    (f : A → A → A → Fin R → A) (view : ThreeView f source first second)
    (x y z : A) :
    Continuation program ⟨test, f x y z⟩
      ⟨exit, f (zeroA A) (addA A y x) (addA A z x)⟩ := by
  have defined : Definable1 A (fun x => ∀ y z,
      Continuation program ⟨test, f x y z⟩
        ⟨exit, f (zeroA A) (addA A y x) (addA A z x)⟩) :=
    FiniteDefinable.all (FiniteDefinable.all (Continuation.defined hPA test exit
      (fun xs => f (xs 0) (xs 1) (xs 2))
      (fun xs => f (zeroA A) (addA A (xs 1) (xs 0)) (addA A (xs 2) (xs 0)))
      (view.defined (.proj 0) (.proj 1) (.proj 2))
      (view.defined (.const _) (definable_add.app₂ (.proj 1) (.proj 0))
        (definable_add.app₂ (.proj 2) (.proj 0)))))
  refine Definable1.induction hPA defined ?_ ?_ x y z
  · intro y z
    simpa only [(basicLaws_of_model hPA).add_zero] using
      Continuation.zero hPA testRow (f (zeroA A) y z) (view.get1 ..)
  · intro x ih y z
    refine (Continuation.dec hPA testRow _ x (view.get1 ..)).trans hPA ?_
    rw [view.put1]
    refine (Continuation.inc hPA firstRow _).trans hPA ?_
    rw [view.get2, view.put2]
    refine (Continuation.inc hPA secondRow _).trans hPA ?_
    rw [view.get3, view.put3]
    simpa only [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ] using
      ih (succA A y) (succA A z)

/-- Two increments into the same destination, for arbitrary model values. -/
theorem double {source target : Fin R} {test addFirst addSecond exit : Fin P}
    (testRow : program test = .decNZ source exit addFirst)
    (firstRow : program addFirst = .inc target addSecond)
    (secondRow : program addSecond = .inc target test)
    (f : A → A → Fin R → A) (view : TwoView f source target) (x y : A) :
    Continuation program ⟨test, f x y⟩
      ⟨exit, f (zeroA A) (addA A y (addA A x x))⟩ := by
  have defined : Definable1 A (fun x => ∀ y,
      Continuation program ⟨test, f x y⟩
        ⟨exit, f (zeroA A) (addA A y (addA A x x))⟩) :=
    .all (Continuation.defined hPA test exit
      (fun xs => f (xs 0) (xs 1))
      (fun xs => f (zeroA A) (addA A (xs 1) (addA A (xs 0) (xs 0))))
      (view.defined (.proj 0) (.proj 1))
      (view.defined (.const _) (definable_add.app₂ (.proj 1)
        (definable_add.app₂ (.proj 0) (.proj 0)))))
  refine Definable1.induction hPA defined ?_ ?_ x y
  · intro y
    simpa only [(basicLaws_of_model hPA).add_zero] using
      Continuation.zero hPA testRow (f (zeroA A) y) (view.get1 ..)
  · intro x ih y
    refine (Continuation.dec hPA testRow _ x (view.get1 ..)).trans hPA ?_
    rw [view.put1]
    refine (Continuation.inc hPA firstRow _).trans hPA ?_
    rw [view.get2, view.put2]
    refine (Continuation.inc hPA secondRow _).trans hPA ?_
    rw [view.get2, view.put2]
    simpa only [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ] using
      ih (succA A (succA A y))

end OpenTuring.RegisterMachine.ModelMacros
