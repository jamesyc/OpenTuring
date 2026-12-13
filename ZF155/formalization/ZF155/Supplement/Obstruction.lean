module
public import ZF155.Search.Nonhalting
public import ZF155.Search.Winning
public import OpenTuring.RegisterMachine.ModelReflection
public import OpenTuring.Arithmetic.NativePA.Reachability

/-! Limits of direct formula translation. The execution argument uses
only a standard-length internal trace, with arbitrary continuation input. -/
@[expose] public section
open OpenTuring.Calculus.GuardedHull.Native
namespace ZF155.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Internal OpenTuring.ArithmeticModel
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.NativePA OpenTuring.RegisterMachine.ModelTransfer
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
local instance : PAModel Nat := model
noncomputable section

private theorem reflect (i : Nat) (s : Bank Nat) (h : Stops i s) :
    OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step program) (ZF155.state i s) := by
  obtain ⟨k,a,b,t,tr,halt⟩ := h
  have nat (n : Nat) : ofNatA (PAM Nat) n = ⟨n⟩ := by
    apply PAM.ext
    induction n with
    | zero => rfl
    | succ n ih =>
      change (ofNatA (PAM Nat) n).raw + 1 = n+1
      rw [ih]
  have input : state i s = ArithRMState.ofNat (PAM Nat) (ZF155.state i s) := by
    simp only [state,ZF155.state,ArithRMState.ofNat,nat]
  rw [input, show k = ofNatA (PAM Nat) k.raw from (nat _).symm] at tr
  exact halts_of_standard_trace pam_models_PA tr halt

open OpenTuring.Calculus.GuardedHull (native_cI native_cQ native_cM)

/-- A producer may be tested with a saved refutation, since its contract
holds for every nonempty stack and continuation. -/
theorem not_produces_of_refutation {I : Interpretation} {u : Nat}
    (neg : Valid I (OpenTuring.Calculus.CGB2.cI u 1)) : ¬ Produces u := by
  intro gen
  let w := cantor (2 : Nat) 0
  have nz : w ≠ 0 := by rw [show w = _ from cantor_nat 2 0]; decide
  have z := pushed nz 0
  have top := pushed z (cI u 1)
  obtain ⟨q,run⟩ := gen (popWord 0 (mpWord 1 (skipWord 0)))
  have r := pop_saved _ u (mpWord 1 (skipWord 0)) 0 0 top
  rw [loaded_pair] at r
  have m := mp _ u (skipWord 0) 0 (cI u 1) 1 z
  simp only [Nat.zero_add,ite_true,loaded_pair] at m
  have halted := reflect _ _ (run _ top (r (m (finish _ nz))))
  apply ready_nonhalting (I := I) (k := 2) (n := 3) q 0 le_rfl _ halted
  simp only [w,cantor_nat,native_cI]
  exact .inr ⟨.push neg (.push .zero .base), .zero, .zero⟩

namespace Variation
open OpenTuring.Calculus.CGB2.Semantics OpenTuring.Store
open scoped Classical

/-- Vary the contents of the empty set at a single, always false
label. Every singleton still represents its element exactly. -/
def contents (r : Nat) (s : Assignment) (y : Universe) : Universe :=
  if y = ∅ ∧ s r = ∅ then {∅} else ZFSet.sUnion y

private theorem lower (r : Nat) (s : Assignment) {x y : Universe}
    (h : x ∈ ZFSet.sUnion y) : x ∈ contents r s y := by
  unfold contents
  split
  next e => simp [e.1] at h
  next => exact h

private theorem upper (r : Nat) (s : Assignment) {x y : Universe}
    (h : x ∈ contents r s y) : x ∈ (ZFSet.sUnion y) ∪ ({∅} : Universe) := by
  apply ZFSet.mem_union.mpr
  unfold contents at h
  split at h
  · exact Or.inr h
  · exact Or.inl h

abbrev r := OpenTuring.Calculus.CGB2.cF

private theorem refutable (s : Assignment) : ¬evaluate (contents r) (decode r) s := by
  simp only [r, decode_falsum, evaluate]
  exact id

private theorem singleton_ne_empty (c : Universe) : ({c} : Universe) ≠ ∅ :=
  fun e => ZFSet.notMem_empty c (e ▸ ZFSet.mem_singleton.mpr rfl)

def interpretation : Interpretation where
  contents := contents r
  encode c := {c}
  next z := ((ZFSet.sUnion z) ∪ ({∅} : Universe)).powerset.powerset
  repr s c := by simp [contents, singleton_ne_empty, ZFSet.sUnion_singleton]
  bound t x z h := by
    apply ZFSet.mem_powerset.mpr
    intro u hu
    apply ZFSet.mem_powerset.mpr
    intro w hw
    exact upper r (t w) (h w (lower r (t w) (ZFSet.mem_sUnion_of_mem hw hu)))
  localAt i := by
    by_cases e : i = r
    · subst i; exact .inr refutable
    · left
      intro s v
      funext y
      simp only [contents, get_set_other _ _ _ _ (Ne.symm e)]

/-- Freeze the tested label at the empty set, then vary the hidden
coordinate between a singleton and the empty set. -/
theorem no_vacuity {i : Nat} (ne : r ≠ i) :
    ¬ Produces (cI (cM i i) (cQ r (cM i i))) := by
  intro gen
  apply not_produces_of_refutation (I := interpretation) _ (produces_gen i (produces_gen r gen))
  intro s
  simp only [native_cQ,native_cM,native_cI, read_imp,read_all,read_mem]
  intro all
  have h := all ∅ ({∅} : Universe)
  simp only [interpretation,contents,update_twice,get_set,get_set_other _ _ _ _ ne.symm] at h
  have no := h (by simp [singleton_ne_empty]) ∅
  simp at no

end Variation

end
end ZF155.Model
