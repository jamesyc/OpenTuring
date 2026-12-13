module
public import OpenTuring.Calculus.GuardedHull.Emitter
public import OpenTuring.Calculus.GuardedHull
public import OpenTuring.RegisterMachine.Blocks.Transfer

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.Emitter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Blocks.Eight
variable {N : Nat} [NeZero N] {program : Program Reg (Fin N)}
variable (E : Execution program V)
noncomputable section

def arithmetic : Operations V :=
  ⟨0, 1, (· + ·), cantor, cantorDecode, cI⟩

theorem decode_pair (a b : V) : cantorDecode (cantor a b) = (a,b) :=
  (cantor_decode_iff _ _ _).mpr rfl

def file (s : Registers V) := clean s.w s.t s.p s.a s.d s.h

set_option synthInstance.maxSize 1024 in
def Op.check (program : Program Reg (Fin N)) (i : Nat) : Op → Bool
  | .push => decide (PushBlock program i)
  | .addH => decide (CopyBlock program i 6)
  | .addA => decide (CopyBlock program i 4)
  | .addD => decide (CopyBlock program i 5)
  | .imp => decide (ImpBlock program i)
  | .inc => decide (incAt program i 2 (i+1))
  | .readH => decide (ReadBlock program i 6)
  | .readD => decide (ReadBlock program i 5)

def check (program : Program Reg (Fin N)) (j : Nat) : List Op → Nat → Bool
  | [], i => i == j
  | op :: ops, i => op.check program i && check program j ops (op.next i)

theorem sound_op (op : Op) (i : Nat) (s : Registers V) (ok : op.check program i = true) :
    E.run i (file s) (op.next i) (file (op.eval arithmetic s)) := by
  obtain ⟨w,t,p,a,d,h⟩ := s
  cases op <;> simp only [Op.check, decide_eq_true_eq] at ok
  · exact push_block E ok w t p a d h
  · exact copy_block E ok (fun x y z => ⟨w,0,y,p,a,d,x,z⟩) (by constructor <;> intros <;> rfl) h t
  · exact copy_block E ok (fun x y z => ⟨w,0,y,p,x,d,h,z⟩) (by constructor <;> intros <;> rfl) a t
  · exact copy_block E ok (fun x y z => ⟨w,0,y,p,a,x,h,z⟩) (by constructor <;> intros <;> rfl) d t
  · exact imp_block E ok w t p a d h
  · exact E.inc ok _
  · exact read_block E ok (fun x y z u => ⟨w,z,t,x,a,d,u,y⟩)
      (by intro; constructor <;> intros <;> rfl) (by intros; rfl) (by intros; rfl) p h
  · exact read_block E ok (fun x y z u => ⟨w,z,t,x,a,u,h,y⟩)
      (by intro; constructor <;> intros <;> rfl) (by intros; rfl) (by intros; rfl) p d

theorem sound_ops {i j : Nat} {ops : List Op} (ok : check program j ops i = true) (s : Registers V) :
    E.run i (file s) j (file (ops.foldl (Op.eval arithmetic) s)) := by
  induction ops generalizing i s with
  | nil => simp only [check, beq_iff_eq] at ok; subst j; exact E.refl i (file s)
  | cons op ops ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
    exact (sound_op E op i s first).trans (ih rest _)

end

end OpenTuring.Calculus.GuardedHull.Emitter
