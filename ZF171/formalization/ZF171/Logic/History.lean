module

public import OpenTuring.SetTheory.BinaryHistory
public import OpenTuring.Theory.ZF.Basic
public import ZF171.Table

open OpenTuring.Logic.Membership

/-! The literal table and halting control select the shared model-internal run. -/

@[expose] public section

namespace ZF171.Logic.RunSemantics
open OpenTuring.Theory.ZF OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.FirstOrder

section
variable {V : Type u} (E : V → V → Prop)

abbrev Move (b : Bool) (a : Action (Fin 171)) (l r l' r' : V) : Prop :=
  TapeMove E b a.write (.ofTape a.direction) l r l' r'

abbrev step : Internal.Configuration V → Internal.Configuration V → Prop :=
  BinaryStep E Fin.val (Transition.toBinary table)

abbrev InternalStep (q l r q' l' r' : V) : Prop := step E ⟨q, l, r⟩ ⟨q', l', r'⟩

theorem internalStep_iff (q l r q' l' r' : V) :
    InternalStep E q l r q' l' r' ↔
      ∃ i : Fin 171, ∃ b : Bool, ∃ a, table i b = some a ∧
        Numeral E i.val q ∧ Numeral E a.next.val q' ∧ Move E b a l r l' r' := by
  unfold InternalStep step BinaryStep
  constructor
  · rintro ⟨i, b, a, ha, hq, move⟩
    obtain ⟨published, entry, rfl⟩ := Option.map_eq_some_iff.mp ha
    have ⟨hq', tape⟩ := (move_iff _ _ _ _ _ _ _).mp move
    exact ⟨i, b, published, entry, hq, hq', tape⟩
  · rintro ⟨i, b, a, entry, hq, hq', tape⟩
    exact ⟨i, b, ⟨a.write, .ofTape a.direction, a.next⟩,
      Option.map_eq_some_iff.mpr ⟨a, entry, rfl⟩, hq,
      (move_iff _ _ _ _ _ _ _).mpr ⟨hq', tape⟩⟩

abbrev EdgeAt (qs ls rs i j : V) : Prop :=
  OpenTuring.SetTheory.Arithmetic.EdgeAt E (step E) qs ls rs i j

abbrev InternalHalts : Prop :=
  HaltingHistory E (step E)
    (fun z c => c.state = z ∧ c.left = z ∧ c.right = z)
    (fun c => ∃ t, Numeral E 120 c.state ∧ BitCons E false t c.right)

theorem internalHalts_iff : InternalHalts E ↔
    ∃ k dom z qs ls rs, NatObject E k ∧ Succ E k dom ∧ OpenTuring.SetTheory.Arithmetic.Empty E z ∧
      FunctionOn E qs dom ∧ FunctionOn E ls dom ∧ FunctionOn E rs dom ∧
      At E qs z z ∧ At E ls z z ∧ At E rs z z ∧
      (∀ i, E i k → ∃ j, Succ E i j ∧ EdgeAt E qs ls rs i j) ∧
      ∃ q r t, At E qs k q ∧ At E rs k r ∧ Numeral E 120 q ∧ BitCons E false t r := by
  constructor
  · rintro ⟨k, d, z, qs, ls, rs, hk, hd, hz, hq, hl, hr,
      ⟨q₀, l₀, r₀, qz, lz, rz, hq₀, hl₀, hr₀⟩, steps,
      q, l, r, qk, lk, rk, t, stop⟩
    change q₀ = z at hq₀
    change l₀ = z at hl₀
    change r₀ = z at hr₀
    subst q₀
    subst l₀
    subst r₀
    exact ⟨k, d, z, qs, ls, rs, hk, hd, hz, hq, hl, hr, qz, lz, rz, steps, q, r, t, qk, rk, stop⟩
  · rintro ⟨k, d, z, qs, ls, rs, hk, hd, hz, hq, hl, hr, qz, lz, rz, steps,
      q, r, t, qk, rk, stop⟩
    obtain ⟨l, lk, _⟩ := hl.1 k ((hd k).mpr (Or.inr rfl))
    exact ⟨k, d, z, qs, ls, rs, hk, hd, hz, hq, hl, hr, ⟨z, z, z, qz, lz, rz, rfl, rfl, rfl⟩,
      steps, q, l, r, qk, lk, rk, t, stop⟩
end

/-- A fixed finite syntax tree accurately describes the run in all first-order ZF models. -/
def RepresentsHalting (H : Formula) : Prop :=
  Closed H ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
    ∀ s : Nat → V, eval E H s ↔ InternalHalts E

end ZF171.Logic.RunSemantics
