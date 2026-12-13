module
public import ZF159.Machine.Program
public import OpenTuring.Calculus.GuardedHull.Emitter.Verification
public meta import Lean

@[expose] public section
namespace ZF159
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
open OpenTuring.Calculus.GuardedHull
open OpenTuring.RegisterMachine.Blocks.Eight
open OpenTuring.Calculus.GuardedHull.Emitter

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (E : Execution program V)
noncomputable section

open Lean in
/-- Translate the paper's postfix alphabet into checked register blocks. -/
macro "opword" word:str : term => do
  let mut ops : Array (TSyntax `term) := #[]
  for c in word.getString.toList do
    let next ← match c with
      | 'a' => pure #[← `(.push), ← `(.addA)]
      | 'd' => pure #[← `(.push), ← `(.addD)]
      | 'h' => pure #[← `(.push), ← `(.addH)]
      | 'P' => pure #[← `(.push)]
      | 'I' => pure #[← `(.imp)]
      | '+' => pure #[← `(.inc)]
      | 'D' => pure #[← `(.readD)]
      | 'H' => pure #[← `(.readH)]
      | _ => Macro.throwErrorAt word "unrecognized formula instruction"
    ops := ops ++ next
  `([$ops,*])

def quantifyOps : List Op := opword "hdI+"
def hilbertOps : List Op := opword "adIDdIHdaIhaIII"
def distributionOps : List Op := opword "hdI+aIaIdI+adI+P++IhII"
private def bundleOps1 : List Op := opword "adI++ahI++IdaI++haI"
private def bundleOps2 : List Op := opword "++IhdI+++IIhdI+++Ia"
private def bundleOps3 : List Op := opword "dhI++IadhI++IaI+Iad"
private def bundleOps4 : List Op := opword "I++ahI++IaI+daI++aI"
private def bundleOps5 : List Op := opword "aIdI+aIdI+IhI+aIhI+"
private def bundleOps6 : List Op := opword "daI++IdI+daI++aIaId"
private def bundleOps7 : List Op := opword "I+aIdI+hdI+++IIdI+a"
private def bundleOps8 : List Op := opword "I+IIP++I"

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem quantify (w t p a d h : V) :
    E.run 37 (clean w t p a d h) 83 (clean (cantor t w) (cQ d h) p a d h) := by
  have run := sound_ops E (i := 37) (j := 83) (ops := quantifyOps)
    (by decide +kernel) ⟨w,t,p,a,d,h⟩
  simp only [quantifyOps, List.foldl_cons, List.foldl_nil, Op.eval,
    arithmetic, decode_pair, zero_add] at run
  exact run

private theorem hilbert (w t p a d h : V) :
    E.run 83 (clean w t p a d h) 308
      (clean (cantor t w) (cAxA7 a (d + cantorLeft p) (h + cantorLeft (cantorRight p)) d)
        (cantorRight (cantorRight p)) a (d + cantorLeft p) (h + cantorLeft (cantorRight p))) := by
  have run := sound_ops E (i := 83) (j := 308) (ops := hilbertOps)
    (by decide +kernel) ⟨w,t,p,a,d,h⟩
  simp only [hilbertOps, List.foldl_cons, List.foldl_nil, Op.eval,
    arithmetic, decode_pair, zero_add] at run
  exact run

private theorem distribute (w t p a d h : V) :
    E.run 308 (clean w t p a d h) 577
      (clean (cantor t w) (distribution a d h) p a d h) := by
  have run := sound_ops E (i := 308) (j := 577) (ops := distributionOps)
    (by decide +kernel) ⟨w,t,p,a,d,h⟩
  simp only [distributionOps, List.foldl_cons, List.foldl_nil, Op.eval,
    arithmetic, decode_pair, zero_add] at run
  exact run

private theorem bundle (w t p a d h : V) :
    E.run 577 (clean w t p a d h) 2165
      (clean (cantor t w) (bundled a d h) p a d h) := by
  change E.run 577 (file ⟨w,t,p,a,d,h⟩) 2165 _
  refine (sound_ops E (i := 577) (j := 782) (ops := bundleOps1) (by decide +kernel) _).trans ?_
  simp only [bundleOps1, List.foldl_cons, List.foldl_nil, Op.eval, arithmetic, decode_pair, zero_add]
  refine (sound_ops E (i := 782) (j := 969) (ops := bundleOps2) (by decide +kernel) _).trans ?_
  simp only [bundleOps2, List.foldl_cons, List.foldl_nil, Op.eval, arithmetic, decode_pair, zero_add]
  refine (sound_ops E (i := 969) (j := 1192) (ops := bundleOps3) (by decide +kernel) _).trans ?_
  simp only [bundleOps3, List.foldl_cons, List.foldl_nil, Op.eval, arithmetic, decode_pair, zero_add]
  refine (sound_ops E (i := 1192) (j := 1391) (ops := bundleOps4) (by decide +kernel) _).trans ?_
  simp only [bundleOps4, List.foldl_cons, List.foldl_nil, Op.eval, arithmetic, decode_pair, zero_add]
  refine (sound_ops E (i := 1391) (j := 1638) (ops := bundleOps5) (by decide +kernel) _).trans ?_
  simp only [bundleOps5, List.foldl_cons, List.foldl_nil, Op.eval, arithmetic, decode_pair, zero_add]
  refine (sound_ops E (i := 1638) (j := 1861) (ops := bundleOps6) (by decide +kernel) _).trans ?_
  simp only [bundleOps6, List.foldl_cons, List.foldl_nil, Op.eval, arithmetic, decode_pair, zero_add]
  refine (sound_ops E (i := 1861) (j := 2078) (ops := bundleOps7) (by decide +kernel) _).trans ?_
  simp only [bundleOps7, List.foldl_cons, List.foldl_nil, Op.eval, arithmetic, decode_pair, zero_add]
  refine (sound_ops E (i := 2078) (j := 2165) (ops := bundleOps8) (by decide +kernel) _).trans ?_
  simp only [bundleOps8, List.foldl_cons, List.foldl_nil, Op.eval, arithmetic, decode_pair, zero_add]
  exact E.refl 2165 _

/-- Evaluate the exact formula word in standard or model-internal arithmetic. -/
theorem emit (w t p a d h : V) :
    let b := d + cantorLeft p
    let c := h + cantorLeft (cantorRight p)
    let q := cantorRight (cantorRight p)
    let stack := cantor (distribution a b c)
      (cantor (cAxA7 a b c d) (cantor (cQ d h) (cantor t w)))
    E.run 37 (clean w t p a d h) 2165 (clean stack (bundled a b c) q a b c) := by
  exact (quantify E w t p a d h).trans
    ((hilbert E ..).trans ((distribute E ..).trans (bundle E ..)))

end
end ZF159
