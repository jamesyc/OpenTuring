module

public import OpenTuring.RegisterMachine.ModelMacros
public import OpenTuring.Arithmetic.Model.PA.CantorDynamics

/-! The exact six-site pairing and eight-site unpairing protocols over arbitrary
PA models. The checked instruction shapes are shared with the native macros.
-/

@[expose] public section
namespace OpenTuring.RegisterMachine.ModelMacros

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model

variable {A : Type} [L_arith.Structure A] {R P : Nat}
variable {program : Program (Fin R) (Fin P)} (hPA : A ⊨ PA)
include hPA

/-- Internal pairing preserves the model's coded halting predicate in both
directions, for arbitrary values of the two input registers. -/
theorem pair {output top work : Fin R} {site : Fin 6 → Fin P} {exit : Fin P}
    (code : Macros.PairCode program output top work site exit)
    (f : A → A → A → Fin R → A) (view : ThreeView f output top work) (t w : A) :
    Continuation program ⟨site 0, f (zeroA A) t w⟩
      ⟨exit, f (pairC A t w) (zeroA A) (zeroA A)⟩ := by
  obtain ⟨incTop, testWork, incOutput, testTop, incWork, finalTest⟩ := code
  have fill (z x y : A) :
      Continuation program ⟨site 1, f x y z⟩
        ⟨site 3, f (addA A x z) (addA A y z) (zeroA A)⟩ :=
    copy hPA testWork incOutput incTop (fun a b c => f b c a)
      ⟨(fun _ _ _ => view.get3 ..), (fun _ _ _ => view.get1 ..),
       (fun _ _ _ => view.get2 ..), (fun _ _ _ _ => view.put3 ..),
       (fun _ _ _ _ => view.put1 ..), (fun _ _ _ _ => view.put2 ..)⟩ z x y
  have transfer (y x z : A) :
      Continuation program ⟨site 3, f x y z⟩
        ⟨site 5, f x (zeroA A) (addA A z y)⟩ :=
    move hPA testTop incWork (fun a b => f x a b)
      ⟨(fun _ _ => view.get2 ..), (fun _ _ => view.get3 ..),
       (fun _ _ _ => view.put2 ..), (fun _ _ _ => view.put3 ..)⟩ y z
  have accumulate (n x : A) :
      Continuation program ⟨site 1, f x (zeroA A) n⟩
        ⟨exit, f (addA A x (pairC A n (zeroA A))) (zeroA A) (zeroA A)⟩ := by
    have defined : Definable1 A (fun n => ∀ x,
        Continuation program ⟨site 1, f x (zeroA A) n⟩
          ⟨exit, f (addA A x (pairC A n (zeroA A))) (zeroA A) (zeroA A)⟩) :=
      .all (Continuation.defined hPA (site 1) exit
        (fun xs => f (xs 1) (zeroA A) (xs 0))
        (fun xs => f (addA A (xs 1) (pairC A (xs 0) (zeroA A))) (zeroA A) (zeroA A))
        (view.defined (.proj 1) (.const _) (.proj 0))
        (view.defined (definable_add.app₂ (.proj 1)
          ((pa_definableFun2_pairC hPA).app₂ (.proj 0) (.const _))) (.const _) (.const _)))
    refine Definable1.induction hPA defined ?_ ?_ n x
    · intro x
      rw [pa_pairC_zero hPA, (basicLaws_of_model hPA).add_zero]
      exact (Continuation.zero hPA testWork _ (view.get3 ..)).trans hPA
        ((Continuation.zero hPA testTop _ (view.get2 ..)).trans hPA
          (Continuation.zero hPA finalTest _ (view.get3 ..)))
    · intro n ih x
      refine (fill (succA A n) x (zeroA A)).trans hPA ((transfer _ _ (zeroA A)).trans hPA ?_)
      simp only [pa_zero_add hPA]
      refine (Continuation.dec hPA finalTest _ n (view.get3 ..)).trans hPA ?_
      rw [view.put3]
      have reorder : addA A x (pairC A (succA A n) (zeroA A)) =
          addA A (addA A x (succA A n)) (pairC A n (zeroA A)) := by
        rw [pa_pairC_axis_succ hPA,
          pa_add_comm hPA (pairC A n (zeroA A)) (succA A n), ← pa_add_assoc hPA]
      rw [reorder]
      exact ih _
  refine (Continuation.inc hPA incTop _).trans hPA ?_
  rw [view.get2, view.put2]
  refine (fill w (zeroA A) (succA A t)).trans hPA ((transfer _ _ (zeroA A)).trans hPA ?_)
  simp only [pa_zero_add hPA, pa_succ_add hPA]
  refine (Continuation.dec hPA finalTest _ (addA A t w) (view.get3 ..)).trans hPA ?_
  rw [view.put3]
  simpa only [pa_pairC_factor hPA] using accumulate (addA A t w) w

/-- Inverse pairing may start at any diagonal coordinate and consume any
model-valued number of successor moves. -/
theorem unpair_offset {input work temporary : Fin R}
    {site : Fin 8 → Fin P} {exit : Fin P}
    (code : Macros.UnpairCode program input work temporary site exit)
    (f : A → A → A → Fin R → A) (view : ThreeView f input work temporary)
    (n x y : A) :
    Continuation program ⟨site 0, f n x y⟩
      ⟨exit, f (sndC A (addA A (pairC A x y) n))
        (fstC A (addA A (pairC A x y) n)) (zeroA A)⟩ := by
  obtain ⟨testInput, testWork, incTemporary, testTemporary, incWork,
    nextDiagonal, finalTest, incInput⟩ := code
  have move (y n z : A) :
      Continuation program ⟨site 3, f n z y⟩
        ⟨site 0, f n (succA A (addA A z y)) (zeroA A)⟩ := by
    have moved := ModelMacros.move hPA testTemporary incWork (fun a b => f n b a)
      ⟨(fun _ _ => view.get3 ..), (fun _ _ => view.get2 ..),
       (fun _ _ _ => view.put3 ..), (fun _ _ _ => view.put2 ..)⟩ y z
    refine moved.trans hPA ?_
    simpa only [view.get2, view.put2] using
      Continuation.inc hPA nextDiagonal (f n (addA A z y) (zeroA A))
  have finish (y x z : A) :
      Continuation program ⟨site 6, f x z y⟩
        ⟨exit, f (addA A x y) z (zeroA A)⟩ :=
    ModelMacros.move hPA finalTest incInput (fun a b => f b z a)
      ⟨(fun _ _ => view.get3 ..), (fun _ _ => view.get1 ..),
       (fun _ _ _ => view.put3 ..), (fun _ _ _ => view.put1 ..)⟩ y x
  have defined : Definable1 A (fun n => ∀ x y,
      Continuation program ⟨site 0, f n x y⟩
        ⟨exit, f (sndC A (addA A (pairC A x y) n))
          (fstC A (addA A (pairC A x y) n)) (zeroA A)⟩) := by
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    apply Continuation.defined hPA
    · exact view.defined (.proj 0) (.proj 1) (.proj 2)
    · have value : FiniteDefinableFunction L_arith A (fun xs : Fin 3 → A =>
          addA A (pairC A (xs 1) (xs 2)) (xs 0)) :=
        definable_add.app₂ ((pa_definableFun2_pairC hPA).app₂ (.proj 1) (.proj 2)) (.proj 0)
      exact view.defined ((pa_definableFun1_sndC hPA).comp value)
        ((pa_definableFun1_fstC hPA).comp value) (.const _)
  refine Definable1.induction hPA defined ?_ ?_ n x y
  · intro x y
    refine (Continuation.zero hPA testInput _ (view.get1 ..)).trans hPA ?_
    simpa only [(basicLaws_of_model hPA).add_zero, pa_sndC_pairC hPA,
      pa_fstC_pairC hPA, pa_zero_add hPA] using finish y (zeroA A) x
  · intro n ih x y
    refine (Continuation.dec hPA testInput _ n (view.get1 ..)).trans hPA ?_
    rw [view.put1]
    rcases pa_cases hPA x with rfl | ⟨x, rfl⟩
    · have shift : addA A (pairC A (zeroA A) y) (succA A n) =
          addA A (pairC A (succA A y) (zeroA A)) n := by
        rw [pa_pairC_wrap hPA, pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]
      rw [shift]
      refine (Continuation.zero hPA testWork _ (view.get2 ..)).trans hPA
        ((move y n (zeroA A)).trans hPA ?_)
      rw [pa_zero_add hPA]
      exact ih (succA A y) (zeroA A)
    · have shift : addA A (pairC A (succA A x) y) (succA A n) =
          addA A (pairC A x (succA A y)) n := by
        rw [pa_pairC_next hPA, pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]
      rw [shift]
      refine (Continuation.dec hPA testWork _ x (view.get2 ..)).trans hPA ?_
      rw [view.put2]
      refine (Continuation.inc hPA incTemporary _).trans hPA ?_
      rw [view.get3, view.put3]
      exact ih x (succA A y)

/-- The inverse-pair core, starting with zero scratch registers. -/
theorem unpair {input work temporary : Fin R}
    {site : Fin 8 → Fin P} {exit : Fin P}
    (code : Macros.UnpairCode program input work temporary site exit)
    (f : A → A → A → Fin R → A) (view : ThreeView f input work temporary) (n : A) :
    Continuation program ⟨site 0, f n (zeroA A) (zeroA A)⟩
      ⟨exit, f (sndC A n) (fstC A n) (zeroA A)⟩ := by
  simpa only [pa_pairC_zero hPA, pa_zero_add hPA] using
    unpair_offset hPA code f view n (zeroA A) (zeroA A)

end OpenTuring.RegisterMachine.ModelMacros
