module
public import ZF159.Search.Words
public import OpenTuring.Calculus.GuardedHull.Transfer
public import OpenTuring.Encoding.Pairing.Cursor

@[expose] public section
namespace ZF159.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticModel
open OpenTuring.RegisterMachine.Blocks.Eight
open OpenTuring.Calculus.GuardedHull

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable section
open scoped Classical

def result (w t p : V) := stops ⟨w,t,p,0,0⟩
abbrev Produces := OpenTuring.Search.StackWords.Produces (result (V := V))

theorem produces_defined : ℒₒᵣ-predicate (Produces (V := V)) := by
  unfold Produces OpenTuring.Search.StackWords.Produces
  apply Language.Definable.all
  apply Language.Definable.exs
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  unfold result
  apply Language.Definable.imp <;> apply Arithmetic.defined <;> defined_frame

theorem produces_gen (d : V) {x : V} (pr : Produces x) : Produces (cQ d x) := by
  apply pr.map
  intro p
  refine ⟨setWord d (resetWord (shifts 5 p)),fun w nz halt => ?_⟩
  exact set_depth w x _ 0 0 d nz (use_quantifier w p d x nz halt)

def pullWord (p : V) := resetWord (shifts 6 p)

theorem produces_mp {a b : V} (imp : Produces (cI a b)) (arg : Produces a) : Produces b := by
  refine imp.combine arg saveWord (fun w t p nz => save_top w t p nz) ?_
  intro p
  refine ⟨pullWord (mpWord b (skipWord (pullWord p))),fun w nz halt => ?_⟩
  let base := cantor 0 w
  have positive := pushed nz 0
  have pull := pop_saved base a (mpWord b (skipWord (pullWord p))) 0 0 (cI a b) positive
  have applyImp := mp_run base a (skipWord (pullWord p)) 0 (cI a b) b positive
  simp only [zero_add, ite_eq_left rfl] at applyImp
  have slide := skip (cantor 0 base) 0 (pullWord p) b b (pushed positive 0)
  rw [cantorRight_pair, cantorLeft_pair] at slide
  exact pull (applyImp (slide (pop_saved w b p b 0 0 nz halt)))

private def clearWord : Nat → V → V
  | 0, p => pullWord p
  | n+1, p => pullWord (clearWord n p)

private theorem clear (xs : List V) (w t p d h : V) (nz : w ≠ 0) :
    Walk ⟨stack xs (cantor 0 w),t,clearWord xs.length p,d,h⟩ ⟨w,t,p,0,0⟩ := by
  induction xs generalizing d h with
  | nil => exact pop_saved w t p d h 0 nz
  | cons x xs ih =>
    exact fun halt => pop_saved (stack xs (cantor 0 w)) t (clearWord xs.length p)
      d h x (stack_ne xs (pushed nz 0)) (ih 0 x halt)

private theorem pick_miss {a d h u x : V} (le : u ≤ d) (hd : h ≠ a) (dd : d ≠ a)
    (mem : x ∈ [bundled a d h, distribution a d h, cAxA7 a d h u]) : Produces x := by
  obtain ⟨r,e⟩ := le_iff_exists_add.mp le
  obtain ⟨pre,post,split⟩ := List.append_of_mem mem
  intro p
  let rest := shifts (pre.length+1) (skipWord (clearWord post.length p))
  refine ⟨setWord u (axWord a r h rest), fun w nz halt => ?_⟩
  let tail := stack post (cantor (cQ u 0) (cantor 0 w))
  have pos := stack_ne post (pushed (pushed nz 0) (cQ u 0))
  have prep := set_depth w 0 (axWord a r h rest) 0 0 u nz
  have emit := axiom_run w 0 rest u 0 a r h nz
  simp only [Frame.axiomNext, cantorLeft_pair, cantorRight_pair, ← e, zero_add,
    ite_eq_right (show ¬(h = a ∨ d = a) from fun eq => eq.elim hd dd)] at emit
  have stackEq : cantor (bundled a d h)
      (cantor (distribution a d h) (cantor (cAxA7 a d h u) (cantor (cQ u 0) (cantor 0 w)))) =
      stack pre (cantor x tail) := by
    simpa only [stack, List.foldr_cons, List.foldr_nil, List.foldr_append, tail] using
      congrArg (fun xs : List V => stack xs (cantor (cQ u 0) (cantor 0 w))) split
  rw [stackEq] at emit
  obtain ⟨top,choose⟩ := select pre tail 0 (skipWord (clearWord post.length p)) 0 x pos
  have finish (xs : List V) (top : V) :
      Walk ⟨stack xs (cantor (cQ u 0) (cantor 0 w)),top,
        skipWord (clearWord xs.length p),0,x⟩ ⟨w,x,p,0,0⟩ := by
    cases xs with
    | nil =>
      have step := skip (cantor (cQ u 0) (cantor 0 w)) top (clearWord 0 p) 0 x
        (pushed (pushed nz 0) (cQ u 0))
      rw [cantorLeft_pair, cantorRight_pair] at step
      exact fun endRun => step (clear [] w x p 0 (cQ u 0) nz endRun)
    | cons y ys =>
      have pos := stack_ne ys (pushed (pushed nz 0) (cQ u 0))
      have step := skip (cantor y (stack ys (cantor (cQ u 0) (cantor 0 w))))
        top (clearWord (ys.length+1) p) 0 x (pushed pos y)
      rw [cantorLeft_pair, cantorRight_pair] at step
      have finish := clear (ys ++ [cQ u 0]) w x p 0 y nz
      simp only [stack, List.foldr_append, List.foldr_cons, List.foldr_nil, List.length_append,
        List.length_cons, List.length_nil, Nat.zero_add] at finish
      exact fun endRun => step (finish endRun)
  exact prep (emit (choose (finish post top halt)))

private theorem pick_collision {a d h u x : V} (le : u ≤ d) (hit : h = a ∨ d = a)
    (mem : x ∈ [distribution a d h, cAxA7 a d h u]) : Produces x := by
  obtain ⟨r,e⟩ := le_iff_exists_add.mp le
  intro p
  let tailWord := if x = distribution a d h then
      skipWord (clearWord 1 p) else shifts 2 (clearWord 0 p)
  let y := if h = a then a else 0
  have bound : cantor 0 y ≤ cantor (a+1) tailWord := by
    apply le_of_lt
    apply cantor_diagonal_lt
    by_cases he : h = a
    · simp only [y, ite_eq_left he, zero_add]
      exact lt_of_lt_of_le (by simp : a < a+1) (by simp)
    · simp only [y, ite_eq_right he, zero_add]
      exact lt_of_lt_of_le (by simp : (0:V) < a+1) (by simp)
  obtain ⟨b,biased⟩ := le_iff_exists_add.mp bound
  refine ⟨setWord u (axWord a r h b),fun w nz halt => ?_⟩
  have prep := set_depth w 0 (axWord a r h b) 0 0 u nz
  have emit := axiom_run w 0 b u 0 a r h nz
  simp only [Frame.axiomNext, cantorLeft_pair, cantorRight_pair, ← e, zero_add, ite_eq_left hit] at emit
  rw [show cantor 0 (if h = a then a else 0) + b = cantor (a+1) tailWord from biased.symm,
    cantorLeft_pair, cantorRight_pair] at emit
  let depth := (if h = a then d else 0)+(a+1)
  let hil := cAxA7 a d h u
  let q := cQ u 0
  let start := stack [hil,q] (cantor 0 w)
  have pos := stack_ne [hil,q] (pushed nz 0)
  by_cases same : x = distribution a d h
  · subst x
    simp only [tailWord, ite_eq_left rfl] at emit
    have shift := skip start 0 (clearWord 1 p) depth (distribution a d h) pos
    simp only [start, stack, List.foldr_cons, List.foldr_nil, cantorLeft_pair, cantorRight_pair] at shift
    exact prep (emit (shift (clear [q] w _ p depth hil nz halt)))
  · have hx : x = hil := by simpa only [List.mem_cons, List.mem_nil_iff, or_false, same, false_or] using mem
    subst x
    simp only [tailWord, ite_eq_right same] at emit
    have first := skip start 0 (skipWord (clearWord 0 p)) depth (distribution a d h) pos
    have second := skip (stack [q] (cantor 0 w)) (distribution a d h) (clearWord 0 p)
      depth hil (stack_ne [q] (pushed nz 0))
    simp only [start, stack, List.foldr_cons, List.foldr_nil, cantorLeft_pair, cantorRight_pair] at first second
    exact prep (emit (first (second (clear [] w _ p depth q nz halt))))

theorem produces_rules : Rules (Produces (V := V)) where
  zero := OpenTuring.Search.StackWords.Produces.zero
  ordered a d h u le := by
    by_cases hit : h = a ∨ d = a
    · exact pick_collision le hit (by simp)
    · exact pick_miss le (fun h => hit (.inl h)) (fun h => hit (.inr h)) (by simp)
  dist a d h := by
    by_cases hit : h = a ∨ d = a
    · exact pick_collision (by simp : (0:V) ≤ d) hit (by simp)
    · exact pick_miss (by simp : (0:V) ≤ d) (fun h => hit (.inl h)) (fun h => hit (.inr h)) (by simp)
  guarded {a d h} ad ah :=
    pick_miss (by simp : (0:V) ≤ d) (Ne.symm ah) (Ne.symm ad) (by simp)
  mp := produces_mp
  gen := produces_gen

/-- A cursor that forces a halt for every ordinary dispatch with a hidden bottom. -/
def Wins (p : V) : Prop :=
  ∀ w t d h, w ≠ 0 → stops ⟨w,t,p,d,h⟩

theorem winning (proof : Produces (1:V)) : ∃ u : V, 4 ≤ u ∧ Wins u := by
  obtain ⟨p,word⟩ := proof (skipWord 0)
  refine ⟨resetWord p,?_,?_⟩
  · have ge : (4:V) ≤ cantor 2 (cantor 1 (cantor 1 p)) := by
      have eq : cantor (0:V) 2 = 5 := (cantor_cast (V := V) 0 2).symm
      have inner : (2:V) ≤ cantor 1 (cantor 1 p) := by
        have bound := OpenTuring.Encoding.Pairing.Cursor.twice_tail (cantor (1:V) (cantor 1 p))
        change cantorRight (cantor (1:V) (cantor 1 p)) + cantorRight (cantor (1:V) (cantor 1 p)) ≤ _ at bound
        rw [cantorRight_pair] at bound
        rw [←one_add_one_eq_two]
        exact le_trans (_root_.add_le_add (le_cantor_left 1 p) (le_cantor_left 1 p)) bound
      have lt : (0:V) + 2 < 2 + cantor 1 (cantor 1 p) := by
        rw [zero_add]
        exact lt_add_of_pos_right _ (lt_of_lt_of_le (by simp : (0:V) < 2) inner)
      have bound := (cantor_diagonal_lt (0:V) 2 2 _ lt).le
      rw [eq] at bound
      exact le_trans (Nat.cast_le.mpr (by decide : 4 ≤ 5)) bound
    simpa only [resetWord, axWord, zero_add, one_add_one_eq_two] using ge
  · intro w t d h nz
    let z := stack (resetEntries d h) (cantor t w)
    have pos := stack_ne (resetEntries d h) (pushed nz t)
    exact reset w t p d h nz (word z pos (detect z 1 0 0 0 pos (by simp)))


end
end ZF159.Model
