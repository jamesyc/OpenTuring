module
import OpenTuring.RegisterMachine.Blocks.Native
import OpenTuring.RegisterMachine.Blocks.Comparison
import OpenTuring.RegisterMachine.Blocks.Transfer

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.Internal
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Blocks.Eight

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {n : Nat} [NeZero n] {program : Program Reg (Fin n)} (E : Execution program V)

open scoped Classical in
-- A non-default pair of registers. The scratch register can be nonzero.
example (c : Comparison) (ok : c.checked program 0 3) (w b t p a d h x : V) :
    E.run c.entry ⟨w,b,t,p,a,d,h,x⟩ (if w = p then c.equal else c.unequal)
      ⟨0,b,t,0,a,d,h,x⟩ :=
  c.runOn E ok (fun u v => ⟨u,b,t,v,a,d,h,x⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) w p

example (i : Nat) (code : UnpairBlock program i 0) (n x y : V) :
    E.run i ⟨n,y,0,0,0,0,0,x⟩ (i+8)
      ⟨cantorRight (cantor x y+n),0,0,0,0,0,0,cantorLeft (cantor x y+n)⟩ :=
  unpair_offset_block E code (fun u v w => ⟨u,w,0,0,0,0,0,v⟩)
    (by constructor <;> intros <;> rfl) n x y

-- The native adapter supplies the same counted run relation to shared blocks.
example {n : Nat} [NeZero n] (program : Program Reg (Fin n)) (i j : Nat) (s t : Bank Nat) :
    (Native.execution program).run i s j t = Native.Walk program i s j t := rfl
