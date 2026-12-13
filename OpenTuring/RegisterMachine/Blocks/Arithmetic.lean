module
public import OpenTuring.RegisterMachine.Blocks.Semantics
public import OpenTuring.Arithmetic.NativePA.RegisterHalting

@[expose] public section
namespace OpenTuring.RegisterMachine.Blocks.Eight
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.NativePA OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelTransfer
open OpenTuring.Internal
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
local instance : PAModel V := model

variable {N : Nat} [NeZero N] {program : Program Reg (Fin N)}
namespace Arithmetic
def state (i : Nat) (s : Bank V) : ArithRMState (PAM V) 8 N :=
  ⟨index i,fun r => ⟨s.get r⟩⟩

def Stops (program : Program Reg (Fin N)) (i : Nat) (s : Bank V) : Prop := ArithRMHalts (PAM V) program (state i s)

def Walk (program : Program Reg (Fin N)) (i : Nat) (s : Bank V) (j : Nat) (t : Bank V) : Prop := Stops program j t → Stops program i s

namespace Walk
variable {i j k : Nat} {s t u : Bank V} {r : Reg}

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem refl (i : Nat) (s : Bank V) : Walk program i s i s := id

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem trans (a : Walk program i s j t) (b : Walk program j t k u) : Walk program i s k u := fun h => a (b h)

private theorem next (step : ArithRMStep (PAM V) program (state i s) (state j t)) :
    Walk program i s j t := arithRMHalts_of_step pam_models_PA _ step

omit [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem update (s : Bank V) (r : Reg) (x : V) :
    (fun a => PAM.mk ((s.put r x).get a)) =
      OpenTuring.Store.set (fun a => PAM.mk (s.get a)) r ⟨x⟩ := by
  rw [Bank.put_get]
  funext a
  by_cases eq : a = r <;> simp [OpenTuring.Store.set,eq]

theorem inc (h : incAt program i r j) (s : Bank V) :
    Walk program i s j (s.put r (s.get r + 1)) := by
  apply next
  have h := h.2.2
  simp only [ArithRMStep,state,h,update]
  rfl

theorem zero (h : decAt program i r k j) (s : Bank V) (z : s.get r = 0) : Walk program i s j s := by
  apply next
  have h := h.2.2.2
  simp only [ArithRMStep,state,h,z]
  exact .inl ⟨rfl,trivial⟩

theorem dec (h : decAt program i r k j) (s : Bank V) (x : V) (z : s.get r = x+1) :
    Walk program i s k (s.put r x) := by
  apply next
  have h := h.2.2.2
  simp only [ArithRMStep,state,h,update,z]
  exact .inr ⟨⟨x⟩,rfl,rfl⟩

theorem jump (h : jumpAt program i j) (s : Bank V) : Walk program i s j s := by
  apply next
  have h := h.2.2
  simp only [ArithRMStep,state,h]

end Walk

variable {l : Nat}
theorem defined (program : Program Reg (Fin N)) (i : Nat) (f : (Fin l → V) → Bank V)
    (df : ∀ r, Language.DefinableFunction ℒₒᵣ (fun v => (f v).get r)) :
    Language.Definable ℒₒᵣ (fun v => Stops program i (f v)) :=
  registerHalting_defined program (index i) (fun v => (f v).get) df

/-- A block can end early. The internal interpreter only requires
transport of halting from its proposed output to its input. -/
def execution (program : Program Reg (Fin N)) : Execution program V where
  run := Walk program
  refl := Walk.refl
  join := Walk.trans
  inc := Walk.inc
  zero := Walk.zero
  dec := Walk.dec
  jump := Walk.jump
  induct df := OpenTuring.ArithmeticModel.induction (df (by
    intro l i j f g hf hg
    exact Language.Definable.imp (defined program j g hg) (defined program i f hf)))

end Arithmetic

end OpenTuring.RegisterMachine.Blocks.Eight
