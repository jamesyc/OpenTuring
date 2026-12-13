module

public import OpenTuring.Theory.ZF.OmegaInduction
public import OpenTuring.SetTheory.Arithmetic.Interpretation
public import OpenTuring.SetTheory.Omega.OrderArithmetic

open OpenTuring.Logic.Membership

/-! Instantiate the PA carrier with the von Neumann natural numbers of an
arbitrary first-order ZF model. The carrier may contain nonstandard numbers. -/

@[expose] public section

namespace OpenTuring.Theory.ZF.FoundationOmega
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Arithmetic
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model

variable (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure Numbers where
  val : V
  isNat : val ∈ (ω : V)

theorem extval {a b : Numbers V} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

noncomputable instance : L_arith.Structure (Numbers V) where
  funMap
  | .zero, _ => ⟨0, zero_mem_ω⟩
  | .succ, v => ⟨succ (v 0).val, ω_succ_closed (v 0).isNat⟩
  | .add, v => ⟨add (v 0).val (v 1).val, add_mem_omega _ _ (v 0).isNat (v 1).isNat⟩
  | .mul, v => ⟨mul (v 0).val (v 1).val, mul_mem_omega _ _ (v 0).isNat (v 1).isNat⟩
  RelMap r _ := _root_.Empty.elim r

local notation "A" => Numbers V
local notation "E" => (fun x y : V => x ∈ y)

theorem order_iff (x y : A) : x.val ∈ y.val ↔ ltA A x y := by
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := omega_add_difference x.val y.val x.isNat y.isNat h
    exact ⟨⟨d,hd⟩,extval _ he.symm⟩
  · rintro ⟨d,hd⟩
    have he := congrArg Numbers.val hd
    change add x.val (succ d.val) = y.val at he
    rw [← he,add_succ _ _ d.isNat]
    rcases omega_lt_trichotomy (0 : V) d.val zero_mem_ω d.isNat with h | h | h
    · apply mem_succ_iff.mpr
      right
      have hle := add_lt_add_left 0 d.val x.val zero_mem_ω d.isNat x.isNat h
      simpa only [OpenTuring.OmegaInterpretation.add_zero] using hle
    · apply mem_succ_iff.mpr
      left
      rw [← h,OpenTuring.OmegaInterpretation.add_zero]
    · exact (omega_zero_le d.val d.isNat h).elim

noncomputable def presentation : OmegaPresentation A E where
  val := Numbers.val
  injective := fun _ _ => extval _
  naturals v := by
    rw [natObject_iff]
    exact ⟨fun h => ⟨⟨v,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.isNat⟩
  zero v := (empty_iff _).trans (by rw [show (zeroA A).val = (0 : V) from rfl,zero_def])
  succ a v := succ_iff _ _
  add a b v := by
    rw [add_iff]
    exact ⟨fun h => h.2.2,fun h => ⟨a.isNat,b.isNat,h⟩⟩
  mul a b v := by
    rw [mul_iff]
    exact ⟨fun h => h.2.2,fun h => ⟨a.isNat,b.isNat,h⟩⟩
  members v a := by
    constructor
    · intro hv
      have hn := IsTransitive.ω.transitive _ a.isNat _ hv
      exact ⟨⟨v,hn⟩,rfl,(order_iff _ _ _).mp hv⟩
    · rintro ⟨i,rfl,hi⟩
      exact (order_iff _ _ _).mpr hi

theorem peano (M : OpenTuring.Theory.ZF.Model E) : A ⊨ PA := by
  apply (presentation V).models_PA M
  · intro a e
    have h := congrArg Numbers.val e
    change succ a.val = (0 : V) at h
    exact omega_zero_le _ a.isNat (h ▸ mem_succ_self a.val)
  · intro a b e
    exact extval _ (succ_inj.mp (congrArg Numbers.val e))
  · intro a
    exact extval _ (OpenTuring.OmegaInterpretation.add_zero a.val)
  · intro a b
    exact extval _ (add_succ a.val b.val b.isNat)
  · intro a
    exact extval _ (OpenTuring.OmegaInterpretation.mul_zero a.val)
  · intro a b
    exact extval _ (mul_succ a.val b.val b.isNat)

end OpenTuring.Theory.ZF.FoundationOmega
