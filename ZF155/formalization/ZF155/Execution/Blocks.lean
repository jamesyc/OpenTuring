module
public import ZF155.Machine.Program
public import OpenTuring.RegisterMachine.LoopInvariant
public import OpenTuring.Verification.VerifyInterval
public import OpenTuring.RegisterMachine.Blocks.Native
public import OpenTuring.RegisterMachine.Blocks.Transfer
public import OpenTuring.RegisterMachine.Blocks.Comparison
public import OpenTuring.Calculus.GuardedHull.Native

@[expose] public section
namespace ZF155
open OpenTuring OpenTuring.RegisterMachine OpenTuring.Encoding.Pairing.Cantor OpenTuring.Calculus.CGB2
open OpenTuring.RegisterMachine.Blocks
export OpenTuring.RegisterMachine.Blocks.Eight (Bank Triple clean)

abbrev label (i : Nat) : PC := Eight.index i
abbrev incAt := Eight.incAt program
abbrev decAt := Eight.decAt program
abbrev jumpAt := Eight.jumpAt program
abbrev MoveBlock := Eight.MoveBlock program
abbrev Compare := Eight.Compare program
abbrev ImpBlock := Eight.ImpBlock program
abbrev CopyBlock := Eight.CopyBlock program
abbrev ReadBlock := Eight.ReadBlock program
abbrev PushBlock := Eight.PushBlock program
abbrev UnpairBlock := Eight.UnpairBlock program

abbrev File := Bank Nat

def state (i : Nat) (s : File) : State Reg PC := ⟨label i, s.get⟩

abbrev Walk := Eight.Native.Walk program

namespace Walk
variable {i j k l : Nat} {s t u : File} {r : Reg}

theorem refl (i : Nat) (s : File) : Walk i s i s := Eight.Native.Walk.refl i s

theorem trans (a : Walk i s j t) (b : Walk j t k u) : Walk i s k u :=
  Eight.Native.Walk.trans a b

theorem inc (h : incAt i r j) (s : File) :
    Walk i s j (s.put r (s.get r + 1)) :=
  (Eight.Native.execution program).inc h s

theorem zero (h : decAt i r k j) (s : File) (z : s.get r = 0) : Walk i s j s :=
  (Eight.Native.execution program).zero h s z

theorem dec (h : decAt i r k j) (s : File) (x : Nat) (z : s.get r = x+1) :
    Walk i s k (s.put r x) :=
  (Eight.Native.execution program).dec h s x z

theorem jump (h : jumpAt i j) (s : File) : Walk i s j s :=
  (Eight.Native.execution program).jump h s

end Walk

open OpenTuring.Internal
theorem native_run (i j : Nat) (s u : File) :
    (Eight.Native.execution program).run i s j u ↔ Walk i s j u := Iff.rfl

theorem move_block {i : Nat} {r s : Reg} (code : MoveBlock i r s)
    (f : Nat → Nat → File)
    (rd : ∀ x y, (f x y).get r = x) (wr : ∀ x y z, (f x y).put r z = f z y)
    (rd' : ∀ x y, (f x y).get s = y) (wr' : ∀ x y z, (f x y).put s z = f x z)
    (x y : Nat) : Walk i (f x y) (i+2) (f 0 (y+x)) :=
  Eight.move_block (Eight.Native.execution program) code f rd wr rd' wr' x y

theorem copy_block {i : Nat} {r : Reg} (code : CopyBlock i r)
    (f : Nat → Nat → Nat → File) (v : Triple f r 2 7) (x t : Nat) :
    Walk i (f x t 0) (i+5) (f x (t+x) 0) :=
  Eight.copy_block (Eight.Native.execution program) code f v x t

theorem push_block {i : Nat} (code : PushBlock i) (w t p a d h : Nat) :
    Walk i (clean w t p a d h) (i+8) (clean (pair t w) 0 p a d h) := by
  simpa only [native_run, cantorRight, cantorLeft, cantorDecode_nat, cantor_nat, cI] using!
    Eight.push_block (Eight.Native.execution program) code w t p a d h

theorem imp_block {i : Nat} (code : ImpBlock i) (w t p a d h : Nat) :
    Walk i (clean w t p a d h) (i+19)
      (clean (unpair w).2 (cI (unpair w).1 t) p a d h) := by
  simpa only [native_run, cantorRight, cantorLeft, cantorDecode_nat, cantor_nat, cI] using!
    Eight.imp_block (Eight.Native.execution program) code w t p a d h

theorem read_block {i : Nat} {r : Reg} (code : ReadBlock i r)
    (f : Nat → Nat → Nat → Nat → File)
    (v : ∀ u, Triple (fun x y z => f x y z u) 3 7 1)
    (rd' : ∀ x y u, (f x y 0 u).get r = u)
    (wr : ∀ x y u z, (f x y 0 u).put r z = f x y 0 z) (p n : Nat) :
    Walk i (f p 0 0 n) (i+10) (f (unpair p).2 0 0 (n+(unpair p).1)) := by
  simpa only [native_run, cantorRight, cantorLeft, cantorDecode_nat, cantor_nat, cI] using!
    Eight.read_block (Eight.Native.execution program) code f v rd' wr p n

theorem unpair_block {i : Nat} {r : Reg} (code : UnpairBlock i r)
    (f : Nat → Nat → Nat → File) (v : Triple f r 7 1) (w : Nat) :
    Walk i (f w 0 0) (i+8) (f (unpair w).2 (unpair w).1 0) := by
  simpa only [native_run, cantorRight, cantorLeft, cantorDecode_nat, cantor_nat, cI] using!
    Eight.unpair_block (Eight.Native.execution program) code f v w

theorem compare_block {i dead diff : Nat} (code : Compare i dead diff)
    (w t p a d h f : Nat) :
    Walk i ⟨w,0,t,p,a,d,h,f⟩ (if h = f then i+8 else diff) (clean w t p a d 0) := by
  have run := Eight.compare_block (Eight.Native.execution program) code w t p a d h f
  by_cases e : h = f <;> simp only [native_run, e, ite_true, ite_false] at run ⊢ <;> exact run

end ZF155
