module
public import ZF155.Execution.Blocks
public import OpenTuring.Calculus.GuardedHull.Emitter.Verification

@[expose] public section
namespace ZF155.Emitter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open OpenTuring.RegisterMachine.Blocks OpenTuring.Calculus.GuardedHull
open OpenTuring.Calculus.GuardedHull.Emitter
variable (E : Eight.Execution program V)
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def generalizeOps : List Op :=
  [.push, .addH, .push, .addD, .imp, .inc]

theorem generalize (w t p a d h : V) :
    E.run 43 (clean w t p a d h) 89 (clean (cantor t w) (cQ d h) p a d h) := by
  have run := sound_ops E (i := 43) (j := 89) (ops := generalizeOps)
    (by decide +kernel) ⟨w,t,p,a,d,h⟩
  simp only [generalizeOps, List.foldl_cons, List.foldl_nil, file, Op.eval, arithmetic, decode_pair, zero_add] at run
  exact run

def hilbertOps : List Op :=
  [.push, .addA, .push, .addD, .imp, .readD, .push, .addD, .imp, .push, .addD, .push, .addA, .imp,
   .readH, .push, .addH, .push, .addA, .imp, .imp, .imp]

theorem hilbert (w t p a d h : V) :
    E.run 89 (clean w t p a d h) 314 (clean (cantor t w) (cAxA7 a (d + (cantorLeft p)) (h + (cantorLeft (cantorRight p))) d) (cantorRight (cantorRight p)) a (d + (cantorLeft p)) (h + (cantorLeft (cantorRight p)))) := by
  have run := sound_ops E (i := 89) (j := 314) (ops := hilbertOps)
    (by decide +kernel) ⟨w,t,p,a,d,h⟩
  simp only [hilbertOps, List.foldl_cons, List.foldl_nil, file, Op.eval, arithmetic, decode_pair, zero_add] at run
  exact run

def distributeOps : List Op :=
  [.push, .addH, .push, .addD, .imp, .inc, .push, .addA, .imp, .push, .addA, .imp, .push, .addD,
   .imp, .inc, .push, .addA, .push, .addD, .imp, .inc, .push, .inc, .inc, .imp, .push, .addH, .imp,
   .imp]

theorem distribute (w t p a d h : V) :
    E.run 314 (clean w t p a d h) 583 (clean (cantor t w) (distribution a d h) p a d h) := by
  have run := sound_ops E (i := 314) (j := 583) (ops := distributeOps)
    (by decide +kernel) ⟨w,t,p,a,d,h⟩
  simp only [distributeOps, List.foldl_cons, List.foldl_nil, file, Op.eval, arithmetic, decode_pair, zero_add] at run
  exact run

def congruentOps : List Op :=
  [.push, .addA, .push, .addD, .imp, .inc, .inc, .push, .addA, .push, .addH, .imp, .inc, .inc,
   .imp, .push, .addD, .push, .addA, .imp, .inc, .inc, .push, .addH, .push, .addA, .imp, .inc,
   .inc, .imp, .push, .addH, .push, .addD, .imp, .inc, .inc, .inc, .imp, .imp, .push, .addH, .push,
   .addD, .imp, .inc, .inc, .inc, .imp]

theorem congruent (w t p a d h : V) :
    E.run 583 (clean w t p a d h) 962 (clean (cantor t w) (congruence a d h) p a d h) := by
  have run := sound_ops E (i := 583) (j := 962) (ops := congruentOps)
    (by decide +kernel) ⟨w,t,p,a,d,h⟩
  simp only [congruentOps, List.foldl_cons, List.foldl_nil, file, Op.eval, arithmetic, decode_pair, zero_add] at run
  exact run

def vacuousOps : List Op :=
  [.push, .addA, .push, .addD, .push, .addH, .imp, .inc, .inc, .imp, .push, .addA, .push, .addD,
   .push, .addH, .imp, .inc, .inc, .imp, .push, .addA, .imp, .inc, .imp]

theorem vacuous (w t p a d h : V) :
    E.run 962 (clean w t p a d h) 1172 (clean (cantor t w) (vacuity a d h) p a d h) := by
  have run := sound_ops E (i := 962) (j := 1172) (ops := vacuousOps)
    (by decide +kernel) ⟨w,t,p,a,d,h⟩
  simp only [vacuousOps, List.foldl_cons, List.foldl_nil, file, Op.eval, arithmetic, decode_pair, zero_add] at run
  exact run

def hullOps : List Op :=
  [.push, .addA, .push, .addD, .imp, .inc, .inc, .push, .addA, .push, .addH, .imp, .inc, .inc,
   .imp, .push, .addA, .imp, .inc, .push, .addD, .push, .addA, .imp, .inc, .inc, .push, .addA,
   .imp, .push, .addA, .imp, .push, .addD, .imp, .inc, .push, .addA, .imp, .push, .addD, .imp,
   .inc, .imp, .push, .addH, .imp, .inc, .push, .addA, .imp, .push, .addH, .imp, .inc, .push,
   .addD, .push, .addA, .imp, .inc, .inc, .imp, .push, .addD, .imp, .inc, .push, .addD, .push,
   .addA, .imp, .inc, .inc, .push, .addA, .imp, .push, .addA, .imp, .push, .addD, .imp, .inc,
   .push, .addA, .imp, .push, .addD, .imp, .inc, .push, .addH, .push, .addD, .imp, .inc, .inc,
   .inc, .imp, .imp, .push, .addD, .imp, .inc, .push, .addA, .imp, .inc, .push, .inc, .inc, .imp]

theorem hull (w t p a d h : V) :
    E.run 1172 (clean w t p a d h) 2133 (clean (cantor t w) (gate a d h) p a d h) := by
  have run := sound_ops E (i := 1172) (j := 2133) (ops := hullOps)
    (by decide +kernel) ⟨w,t,p,a,d,h⟩
  simp only [hullOps, List.foldl_cons, List.foldl_nil, file, Op.eval, arithmetic, decode_pair, zero_add] at run
  exact run

def saveOps : List Op :=
  [.push]

theorem save (w t p a d h : V) :
    E.run 2133 (clean w t p a d h) 2141 (clean (cantor t w) (0) p a d h) := by
  have run := sound_ops E (i := 2133) (j := 2141) (ops := saveOps)
    (by decide +kernel) ⟨w,t,p,a,d,h⟩
  simp only [saveOps, List.foldl_cons, List.foldl_nil, file, Op.eval, arithmetic] at run
  exact run

/-- Check the entire emission region once, including the endpoint of
each independent sequence. Both executions use the same checked code. -/
theorem emit (w t p a d h : V) :
    let b := d + cantorLeft p
    let c := h + cantorLeft (cantorRight p)
    let q := cantorRight (cantorRight p)
    let z := cantor (cAxA7 a b c d) (cantor (cQ d h) (cantor t w))
    E.run 43 (clean w t p a d h) 2141
      (clean (cantor (gate a b c) (cantor (vacuity a b c)
        (cantor (congruence a b c) (cantor (distribution a b c) z)))) 0 q a b c) := by
  intro b c q z
  let y := cantor (cQ d h) (cantor t w)
  refine (generalize E w t p a d h).trans ?_
  refine (hilbert E _ _ _ _ _ _).trans ?_
  refine (distribute E y (cAxA7 a b c d) q a b c).trans ?_
  refine (congruent E z (distribution a b c) q a b c).trans ?_
  refine (vacuous E _ _ _ _ _ _).trans ?_
  refine (hull E _ _ _ _ _ _).trans ?_
  exact save E _ _ _ _ _ _

end

end ZF155.Emitter
