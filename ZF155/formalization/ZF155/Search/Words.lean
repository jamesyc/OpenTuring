module
public import ZF155.Execution.ModelDispatch
public import OpenTuring.Search.StackWords

@[expose] public section
namespace ZF155.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticModel
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable section

open scoped Classical

export OpenTuring.Search.StackWords (skipWord pushed nonzero_top stack stack_ne shifts)

def mpWord (b p : V) := cantor 1 (cantor b p)
def axWord (a b c m p : V) := cantor (a+1+1) (cantor b (cantor c (cantor m p)))

theorem skip (w t p d h : V) (nz : w ≠ 0) :
    Walk 20 (clean w t (skipWord p) 0 d h) 20 (loaded w h p d) := by
  have r := dispatch w t (skipWord p) d h nz
  rw [skipWord, cantorRight_pair,cantorLeft_pair] at r
  have f : decAt 41 4 42 2305 := by decide +kernel
  exact r.trans ((Walk.zero f _ rfl).trans (shift _ _ _ _ _))

theorem mp (w t p d h b : V) (nz : w ≠ 0) :
    let x := d+b
    Walk 20 (clean w t (mpWord b p) 0 d h) 20
      (loaded w (if h = cI t x then x else 0) p (if h = cI t x then 0 else x)) := by
  have r := dispatch w t (mpWord b p) d h nz
  rw [mpWord,cantorRight_pair,cantorLeft_pair] at r
  have f : decAt 41 4 42 2305 := by decide +kernel
  have s : decAt 42 4 43 2249 := by decide +kernel
  have act := apply_rule w t (cantor b p) d h
  simp only [cantorLeft_pair,cantorRight_pair] at act
  have step := Walk.dec f (clean w t (cantor b p) 1 d h) 0 (by change (1 : V) = 0+1; rw [zero_add])
  exact r.trans (step.trans ((Walk.zero s _ rfl).trans act))

theorem ax (w t p d h a b c m : V) (nz : w ≠ 0) :
    Walk 20 (clean w t (axWord a b c m p) 0 d h) 20
      (loaded (emitted w t a (d+b) (h+c) d h) 0 p (a+m)) := by
  have r := dispatch w t (axWord a b c m p) d h nz
  rw [axWord,cantorRight_pair,cantorLeft_pair] at r
  have act := axioms w t (cantor b (cantor c (cantor m p))) a d h
  simp only [cantorLeft_pair,cantorRight_pair] at act
  exact r.trans ((ax_branch _ _ _ a _ _).trans act)

private def observes (s t p d : V) := Stops 20 (loaded s t p d)

private theorem canSkip : OpenTuring.Search.StackWords.CanSkip (observes (V := V)) := by
  intro w t p d h nz
  unfold observes
  rw [loaded_pair]
  exact skip w t p d h nz

theorem select (xs : List V) (w t p d h : V) (nz : w ≠ 0) :
    ∃ u, Walk 20 (loaded (stack xs (cantor h w)) t (shifts xs.length p) d)
      20 (clean w u p 0 d h) := by
  obtain ⟨u,r⟩ := OpenTuring.Search.StackWords.select canSkip xs w t p d h nz
  unfold observes at r
  rw [loaded_pair] at r
  exact ⟨u,r⟩

theorem take_top (xs : List V) (w t p d h : V) (nz : w ≠ 0) :
    Walk 20 (loaded (stack xs (cantor h w)) t (shifts xs.length (skipWord p)) d)
      20 (loaded w h p d) :=
  OpenTuring.Search.StackWords.take_top canSkip xs w t p d h nz

theorem entries_zero (d h : V) :
    entries 0 d (h+1) =
      (if d = 0 then [] else [gate 0 d (h+1),vacuity 0 d (h+1)]) ++
        [congruence 0 d (h+1),distribution 0 d (h+1)] := by
  by_cases e : d = 0 <;> simp [entries,e,Ne.symm]

/-- Save T under a fixed number of entries, and reset D to zero. -/
def popWord (d p : V) :=
  axWord 0 0 1 0 (shifts (if d = 0 then 4 else 6) (skipWord p))

theorem pop_saved (w t p d h : V) (nz : w ≠ 0) :
    Walk 20 (clean w t (popWord d p) 0 d h) 20 (loaded w t p 0) := by
  let xs := entries 0 d (h+1) ++ [cAxA7 0 d (h+1) d,cQ d h]
  have len : xs.length = if d = 0 then 4 else 6 := by
    unfold xs
    rw [entries_zero]
    split <;> rfl
  unfold popWord
  rw [←len]
  refine (ax _ _ _ _ _ _ _ _ _ nz).trans ?_
  have r := take_top xs w 0 p 0 t nz
  simp only [stack,xs,List.foldr_append,List.foldr_cons,List.foldr_nil] at r
  simp only [emitted,add_zero]
  exact r

/-- With zero target and depth, either outcome of MP clears T.
The command leaves the previous T in H. -/
def moveWord (p : V) := axWord 0 0 1 0 (shifts 3 (mpWord 0 p))

theorem move_top (w t p h : V) (nz : w ≠ 0) :
    Walk 20 (clean w t (moveWord p) 0 0 h) 20 (clean w 0 p 0 0 t) := by
  let xs := [congruence 0 0 (h+1),distribution 0 0 (h+1),cAxA7 0 0 (h+1) 0]
  obtain ⟨u,r⟩ := select xs (cantor t w) 0 (mpWord 0 p) 0 (cQ 0 h) (pushed nz t)
  have m := mp (cantor t w) u p 0 (cQ 0 h) 0 (pushed nz t)
  simp only [zero_add,ite_self,loaded_pair] at m
  refine (ax _ _ _ _ _ 0 0 1 0 nz).trans ?_
  simp only [emitted,add_zero,entries_zero,ite_true,List.nil_append]
  exact r.trans m

end
end ZF155.Model
