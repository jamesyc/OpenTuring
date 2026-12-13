module
public import OpenTuring.Calculus.CGB2.Semantics.Decoder
open OpenTuring.Encoding.Pairing

@[expose] public section

namespace OpenTuring.Calculus.CGB2.Semantics
open Primitive OpenTuring.Calculus.CGB2

theorem update_twice {V : Type u} (s : Nat → V) (x : Nat) (a b : V) :
    OpenTuring.Store.set (OpenTuring.Store.set s x a) x b = OpenTuring.Store.set s x b := by
  funext i
  by_cases h : i = x <;> simp only [OpenTuring.Store.set, h, ↓reduceIte]

theorem update_current {V : Type u} (s : Nat → V) (x : Nat) :
    OpenTuring.Store.set s x (s x) = s := by
  funext i
  by_cases h : i = x
  · subst i; simp only [OpenTuring.Store.set, ite_true]
  · simp only [OpenTuring.Store.set, h, ↓reduceIte]

theorem update_comm {V : Type u} (s : Nat → V) {x y : Nat} (different : x ≠ y) (a b : V) :
    OpenTuring.Store.set (OpenTuring.Store.set s x a) y b = OpenTuring.Store.set (OpenTuring.Store.set s y b) x a := by
  funext i
  by_cases hx : i = x <;> by_cases hy : i = y
  · exact (different (hx.symm.trans hy)).elim
  · simp only [OpenTuring.Store.set, hx, different, ↓reduceIte]
  · simp only [OpenTuring.Store.set, hy, Ne.symm different, ↓reduceIte]
  · simp only [OpenTuring.Store.set, hx, hy, ↓reduceIte]

/-- Every decoded formula reads labels below its numerical code. This also
covers noncanonical truth/falsity codes, without expanding a closed numeral. -/
theorem decode_eval_agrees_below {V : Type u} (mem nativeE : V → V → Prop)
    (n : Nat) (s t : Nat → V) (same : ∀ i, i < n → s i = t i) :
    (decode n).eval mem nativeE s ↔ (decode n).eval mem nativeE t := by
  induction n using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    by_cases small : n < 4
    · rw [decode_small small]
      rcases n with _ | ⟨_ | ⟨_ | ⟨_ | n⟩⟩⟩ <;> try rfl
    · have left : (Cantor.unpair ((n - 4) / 4)).1 < n := by
        have := OpenTuring.Encoding.Pairing.Cantor.unpair_left_le ((n - 4) / 4)
        omega
      have right : (Cantor.unpair ((n - 4) / 4)).2 < n := by
        have := OpenTuring.Encoding.Pairing.Cantor.unpair_right_le ((n - 4) / 4)
        omega
      rw [decode, dite_eq_right small]
      split
      · exact imp_congr
          (ih _ right s t (fun i hi => same i (Nat.lt_trans hi right)))
          (ih _ left s t (fun i hi => same i (Nat.lt_trans hi left)))
      · apply forall_congr'
        intro v
        apply ih _ right
        intro i hi
        by_cases h : i = (Cantor.unpair ((n - 4) / 4)).1
        · simp only [OpenTuring.Store.set, h, ite_true]
        · simp only [OpenTuring.Store.set, h, ite_false]
          exact same i (Nat.lt_trans hi right)
      · simp only [Formula.eval, same _ left, same _ right]
      · simp only [Formula.eval, same _ left, same _ right]

theorem holds_agrees_below {V : Type u} (mem : V → V → Prop)
    (n : Nat) (s t : Nat → V) (same : ∀ i, i < n → s i = t i) :
    Holds mem s n ↔ Holds mem t n :=
  decode_eval_agrees_below mem (fun x y => x ≠ y) n s t same

theorem holds_update_self {V : Type u} (mem : V → V → Prop)
    (n : Nat) (s : Nat → V) (v : V) :
    Holds mem (OpenTuring.Store.set s n v) n ↔ Holds mem s n :=
  holds_agrees_below mem n _ _ (fun i hi => by simp [OpenTuring.Store.set, Nat.ne_of_lt hi])

/-- Syntactic formulas inherit the same bound from exact decoding. -/
theorem eval_agrees_below_code {V : Type u} (mem nativeE : V → V → Prop)
    (p : Formula) (s t : Nat → V) (same : ∀ i, i < p.code → s i = t i) :
    p.eval mem nativeE s ↔ p.eval mem nativeE t := by
  simpa only [decode_code] using decode_eval_agrees_below mem nativeE p.code s t same

theorem eval_update_at_code {V : Type u} (mem nativeE : V → V → Prop)
    (p : Formula) (s : Nat → V) (v : V) :
    p.eval mem nativeE (OpenTuring.Store.set s p.code v) ↔ p.eval mem nativeE s :=
  eval_agrees_below_code mem nativeE p _ _ (fun i hi => by simp [OpenTuring.Store.set, Nat.ne_of_lt hi])

theorem holds_update_at_code {V : Type u} (mem : V → V → Prop)
    (p : Formula) (s : Nat → V) (v : V) :
    Holds mem (OpenTuring.Store.set s p.code v) p.code ↔ Holds mem s p.code :=
  holds_update_self mem p.code s v

theorem code_at_least_two (p : Formula) : 2 ≤ p.code := by
  have positive := p.code_positive
  have notOne := p.code_ne_one
  omega

end OpenTuring.Calculus.CGB2.Semantics
