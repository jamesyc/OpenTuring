module
public import ZF155.Execution.Blocks
public import OpenTuring.RegisterMachine.Blocks.Arithmetic
public import OpenTuring.Calculus.GuardedHull

@[expose] public section
namespace ZF155.Model
open OpenTuring.RegisterMachine.Blocks
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.NativePA OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelTransfer
open OpenTuring.Internal
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := model

def state (i : Nat) (s : Bank V) : ArithRMState (PAM V) 8 2313 :=
  ⟨label i,fun r => ⟨s.get r⟩⟩

def Stops (i : Nat) (s : Bank V) : Prop := ArithRMHalts (PAM V) program (state i s)

def Walk (i : Nat) (s : Bank V) (j : Nat) (t : Bank V) : Prop := Stops j t → Stops i s

namespace Walk
variable {i j k : Nat} {s t u : Bank V} {r : Reg}

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem refl (i : Nat) (s : Bank V) : Walk i s i s := id

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem trans (a : Walk i s j t) (b : Walk j t k u) : Walk i s k u := fun h => a (b h)

theorem inc (h : incAt i r j) (s : Bank V) :
    Walk i s j (s.put r (s.get r + 1)) :=
  (Eight.Arithmetic.execution (V := V) program).inc h s

theorem zero (h : decAt i r k j) (s : Bank V) (z : s.get r = 0) : Walk i s j s :=
  (Eight.Arithmetic.execution (V := V) program).zero h s z

theorem dec (h : decAt i r k j) (s : Bank V) (x : V) (z : s.get r = x+1) :
    Walk i s k (s.put r x) :=
  (Eight.Arithmetic.execution (V := V) program).dec h s x z

theorem jump (h : jumpAt i j) (s : Bank V) : Walk i s j s :=
  (Eight.Arithmetic.execution (V := V) program).jump h s

end Walk

variable {l : Nat}
theorem defined (i : Nat) (f : (Fin l → V) → Bank V)
    (df : ∀ r, Language.DefinableFunction ℒₒᵣ (fun v => (f v).get r)) :
    Language.Definable ℒₒᵣ (fun v => Stops i (f v)) :=
  Eight.Arithmetic.defined program i f df

open scoped OpenTuring.RegisterMachine.Blocks.Eight
macro "model_loop" : tactic => `(tactic| (
  unfold Walk
  repeat' apply Language.Definable.all
  apply Language.Definable.imp <;> apply defined <;> defined_frame))

export OpenTuring.Calculus.GuardedHull (cI cQ cM cE cAxA7 distribution congruence vacuity cover gate)
open scoped Classical
theorem move_block {i : Nat} {r s : Reg} (code : MoveBlock i r s)
    (f : V → V → Bank V)
    (rd : ∀ x y, (f x y).get r = x) (wr : ∀ x y z, (f x y).put r z = f z y)
    (rd' : ∀ x y, (f x y).get s = y) (wr' : ∀ x y z, (f x y).put s z = f x z)
    (x y : V) : Walk i (f x y) (i+2) (f 0 (y+x)) :=
  Eight.move_block (Eight.Arithmetic.execution (V := V) program) code f rd wr rd' wr' x y

theorem copy_block {i : Nat} {r : Reg} (code : CopyBlock i r)
    (f : V → V → V → Bank V) (v : Triple f r 2 7) (x t : V) :
    Walk i (f x t 0) (i+5) (f x (t+x) 0) :=
  Eight.copy_block (Eight.Arithmetic.execution (V := V) program) code f v x t

theorem push_block {i : Nat} (code : PushBlock i) (w t p a d h : V) :
    Walk i (clean w t p a d h) (i+8) (clean (cantor t w) 0 p a d h) :=
  Eight.push_block (Eight.Arithmetic.execution (V := V) program) code w t p a d h

theorem imp_block {i : Nat} (code : ImpBlock i) (w t p a d h : V) :
    Walk i (clean w t p a d h) (i+19)
      (clean (cantorRight w) (cI (cantorLeft w) t) p a d h) :=
  Eight.imp_block (Eight.Arithmetic.execution (V := V) program) code w t p a d h

theorem read_block {i : Nat} {r : Reg} (code : ReadBlock i r)
    (f : V → V → V → V → Bank V)
    (v : ∀ u, Triple (fun x y z => f x y z u) 3 7 1)
    (rd' : ∀ x y u, (f x y 0 u).get r = u)
    (wr : ∀ x y u z, (f x y 0 u).put r z = f x y 0 z) (p n : V) :
    Walk i (f p 0 0 n) (i+10) (f (cantorRight p) 0 0 (n+(cantorLeft p))) :=
  Eight.read_block (Eight.Arithmetic.execution (V := V) program) code f v rd' wr p n

theorem unpair_block {i : Nat} {r : Reg} (code : UnpairBlock i r)
    (f : V → V → V → Bank V) (v : Triple f r 7 1) (w : V) :
    Walk i (f w 0 0) (i+8) (f (cantorRight w) (cantorLeft w) 0) :=
  Eight.unpair_block (Eight.Arithmetic.execution (V := V) program) code f v w

theorem compare_block {i dead diff : Nat} (code : Compare i dead diff)
    (w t p a d h f : V) :
    Walk i ⟨w,0,t,p,a,d,h,f⟩ (if h = f then i+8 else diff) (clean w t p a d 0) :=
  Eight.compare_block (Eight.Arithmetic.execution (V := V) program) code w t p a d h f

end ZF155.Model
