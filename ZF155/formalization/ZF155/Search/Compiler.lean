module
public import ZF155.Search.Words

@[expose] public section
namespace ZF155.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticModel
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable section

open scoped Classical OpenTuring.RegisterMachine.Blocks.Eight

/-- Save one result and clear both argument registers. The first move
leaves T zero, so the second one also clears H. -/
def pushWord (p : V) := axWord 0 0 1 0 (shifts 3 (moveWord (moveWord p)))

theorem save_top (w t p h : V) (nz : w ≠ 0) :
    Walk 20 (clean w t (pushWord p) 0 0 h) 20 (clean (cantor t w) 0 p 0 0 0) := by
  let xs := [congruence 0 0 (h+1),distribution 0 0 (h+1),cAxA7 0 0 (h+1) 0]
  obtain ⟨u,r⟩ := select xs (cantor t w) 0 (moveWord (moveWord p)) 0 (cQ 0 h) (pushed nz t)
  refine (ax _ _ _ _ _ 0 0 1 0 nz).trans ?_
  simp only [emitted,add_zero,entries_zero,ite_true,List.nil_append]
  exact r.trans ((move_top _ _ _ _ (pushed nz t)).trans (move_top _ _ _ _ (pushed nz t)))

/-- Failure against zero sets the depth to the chosen variable.
This is also the input convention for generalization. -/
theorem set_depth (w t p d : V) (nz : w ≠ 0) :
    Walk 20 (clean w t (pushWord (mpWord d p)) 0 0 0) 20 (clean w 0 p 0 d t) := by
  have r := mp (cantor t w) 0 p 0 0 d (pushed nz t)
  simp only [zero_add,ite_eq_right (zero_ne_imp _ _),loaded_pair] at r
  exact (save_top _ _ _ _ nz).trans r

def result (w t p : V) := Stops 20 (clean w t p 0 0 0)
abbrev Produces := OpenTuring.Search.StackWords.Produces (result (V := V))

theorem produces_defined : ℒₒᵣ-predicate (Produces (V := V)) := by
  unfold Produces OpenTuring.Search.StackWords.Produces
  apply Language.Definable.all
  apply Language.Definable.exs
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  unfold result
  apply Language.Definable.imp <;> apply defined <;> defined_frame

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem produces_zero : Produces (0 : V) :=
  OpenTuring.Search.StackWords.Produces.zero

/-- Store a zero sentinel, then the implication. The antecedent compiler
preserves both. Retrieve the implication without disturbing the antecedent. -/
theorem produces_mp {a b : V} (imp : Produces (cI a b)) (arg : Produces a) : Produces b := by
  refine imp.combine arg pushWord (fun w t p nz => save_top w t p 0 nz) ?_
  intro p
  refine ⟨popWord 0 (mpWord b p),fun w nz => ?_⟩
  have z := pushed nz 0
  have i := pushed z (cI a b)
  have r := pop_saved _ a (mpWord b p) 0 0 i
  rw [loaded_pair] at r
  have m := mp _ a p 0 (cI a b) b z
  simp only [zero_add,ite_true,loaded_pair] at m
  exact r.trans m

theorem produces_gen (d : V) {x : V} (pr : Produces x) : Produces (cQ d x) := by
  apply pr.map
  intro p
  let xs := entries 0 d (x+1) ++ [cAxA7 0 d (x+1) d]
  let rest := axWord 0 0 1 0 (shifts xs.length (skipWord p))
  refine ⟨pushWord (mpWord d rest),fun w nz => (set_depth _ _ _ _ nz).trans ?_⟩
  refine (ax _ _ _ _ _ 0 0 1 0 nz).trans ?_
  have sel := take_top xs (cantor 0 w) 0 p 0 (cQ d x) (pushed nz 0)
  rw [loaded_pair] at sel
  simp only [stack,xs,List.foldr_append,List.foldr_cons,List.foldr_nil] at sel
  simp only [emitted,add_zero]
  exact sel

/-- Drop a known suffix below a selected axiom. Only the first pop
depends on its original depth. -/
def discard : List V → V → V → V
  | [], _, p => p
  | _ :: xs, d, p => popWord d (discard xs 0 p)

theorem discard_run (xs : List V) (w t p d : V) (nz : w ≠ 0) (ok : xs = [] → d = 0) :
    Walk 20 (loaded (stack xs (cantor 0 w)) t (discard xs d p) d) 20 (clean w t p 0 0 0) := by
  induction xs generalizing d with
  | nil =>
    simp only [stack,List.foldr_nil,loaded_pair,discard,ok rfl]
    exact Walk.refl _ _
  | cons x xs ih =>
    simp only [stack,List.foldr_cons,loaded_pair,discard]
    exact (pop_saved _ _ _ _ _ (stack_ne xs (pushed nz 0))).trans (ih 0 (fun _ => rfl))

theorem produces_entry (a b c d : V) (le : d ≤ b) {x : V}
    (mem : x ∈ entries a b c ++ [cAxA7 a b c d]) : Produces x := by
  obtain ⟨u,e⟩ := le_iff_exists_add.mp le
  obtain ⟨xs,ys,split⟩ := List.append_of_mem mem
  let zs := ys ++ [cQ d 0]
  intro p
  let rest := axWord a u c 0 (shifts xs.length (skipWord (discard zs a p)))
  refine ⟨pushWord (mpWord d rest),fun w nz => (set_depth _ _ _ _ nz).trans ?_⟩
  refine (ax _ _ _ _ _ a u c 0 nz).trans ?_
  have sel := take_top xs (stack zs (cantor 0 w)) 0 (discard zs a p) a x
    (stack_ne zs (pushed nz 0))
  have same : emitted w 0 a b c d 0 = stack xs (cantor x (stack zs (cantor 0 w))) := by
    have eq := congrArg (fun l : List V => l.foldr cantor (cantor (cQ d 0) (cantor 0 w))) split
    simp only [List.foldr_append,List.foldr_cons,List.foldr_nil] at eq
    simpa only [stack,zs,List.foldr_append,List.foldr_cons,List.foldr_nil,emitted] using eq
  rw [←e,zero_add,add_zero,same]
  exact sel.trans (discard_run zs w x p a nz (by simp [zs]))

end
end ZF155.Model
