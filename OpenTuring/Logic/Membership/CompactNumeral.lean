module
public import OpenTuring.Logic.SetScope

/-! Exact-length paths and numerals with logarithmic syntax. The halving
happens in the compiler, not inside the membership structure. -/
@[expose] public section
namespace OpenTuring.Logic.Membership
namespace UncheckedSetFormula

/-- A binary predicate built from two binder levels. -/
abbrev BinaryBuilder := Nat → Nat → UncheckedSetFormula

/-- Test both halves of a path with a single occurrence of the half-path
formula. The universal guard selects just the two pairs to check. -/
def guardedDouble (p : BinaryBuilder) (a b : Nat) : UncheckedSetFormula :=
  someSet fun m => every fun u => every fun v =>
    implies (either (both (eq u a) (eq v m)) (both (eq u m) (eq v b))) (p u v)

def appendEdge (p edge : BinaryBuilder) (a b : Nat) : UncheckedSetFormula :=
  someSet fun m => both (p a m) (edge m b)

/-- Read the bits after the leading one. Structural recursion on the bit
count also keeps kernel reduction independent of the unary magnitude. -/
def powerBits (edge : BinaryBuilder) : Nat → Nat → BinaryBuilder
  | 0, _ => edge
  | k + 1, n =>
    let twice := guardedDouble (powerBits edge k (n / 2))
    if n % 2 = 0 then twice else appendEdge twice edge

/-- Reachability by exactly `n` edges. Length zero means equality. -/
def compactPower (edge : BinaryBuilder) (n : Nat) : BinaryBuilder :=
  if n = 0 then eq else powerBits edge n.log2 n

theorem compactPower_step (edge : BinaryBuilder) {n : Nat} (hn : 2 ≤ n) :
    compactPower edge n =
      let twice := guardedDouble (compactPower edge (n / 2))
      if n % 2 = 0 then twice else appendEdge twice edge := by
  simp only [compactPower, ite_eq_right (show n ≠ 0 by omega), ite_eq_right (show n / 2 ≠ 0 by omega)]
  rw [Nat.log2_def n, ite_eq_left hn, powerBits]

theorem scope_compactPower {edge : BinaryBuilder}
    (he : ∀ {d a b}, a < d → b < d → Scoped d (edge a b))
    (n : Nat) {d a b : Nat} (ha : a < d) (hb : b < d) :
    Scoped d (compactPower edge n a b) := by
  induction n using Nat.strongRecOn generalizing d a b with
  | ind n ih =>
    match n with
    | 0 => exact scope_eq ha hb
    | 1 => exact he ha hb
    | n + 2 =>
      rw [compactPower_step edge (by omega)]
      have half := @ih ((n + 2) / 2) (by omega)
      dsimp only
      split <;> simp (disch := omega) only [appendEdge, guardedDouble, scope_someSet, scope_every,
        scope_impl, scope_either, scope_both, scope_eq, he, half, and_self]

variable {V : Type u} {E : V → V → Prop} {d : Nat} {env : Nat → V} {default : V}

/-- External iteration of a relation, with no assumption on its witnesses. -/
def PathLen (R : V → V → Prop) : Nat → V → V → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ m, PathLen R k a m ∧ R m b

theorem pathLen_add (R : V → V → Prop) (m n : Nat) (a b : V) :
    PathLen R (m + n) a b ↔ ∃ c, PathLen R m a c ∧ PathLen R n c b := by
  induction n generalizing b with
  | zero =>
    constructor
    · intro h
      exact ⟨b, h, rfl⟩
    · rintro ⟨_, h, rfl⟩
      exact h
  | succ n ih =>
    change (∃ d, PathLen R (m + n) a d ∧ R d b) ↔
      (∃ c, PathLen R m a c ∧ ∃ d, PathLen R n c d ∧ R d b)
    simp only [ih]
    constructor
    · rintro ⟨d, ⟨c, p, q⟩, last⟩
      exact ⟨c, p, d, q, last⟩
    · rintro ⟨c, p, d, q, last⟩
      exact ⟨d, ⟨c, p, q⟩, last⟩

/-- `p` denotes `R` at every depth, assignment and pair of in-scope levels. -/
def DenotesBinary (E R : V → V → Prop) (p : BinaryBuilder) : Prop :=
  ∀ {d env default a b}, a < d → b < d →
    (holds E (p a b) d env default ↔ R (env a) (env b))

theorem holds_guardedDouble {p : BinaryBuilder} {R : V → V → Prop} (hp : DenotesBinary E R p)
    {a b : Nat} (ha : a < d) (hb : b < d) :
    holds E (guardedDouble p a b) d env default ↔ ∃ m, R (env a) m ∧ R m (env b) := by
  unfold DenotesBinary at hp
  simp (disch := omega) only [guardedDouble, holds_someSet, holds_every, holds_implies,
    holds_either, holds_both, holds_eq, hp, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]
  constructor
  · rintro ⟨m, h⟩
    exact ⟨m, h (env a) m (Or.inl ⟨rfl, rfl⟩), h m (env b) (Or.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨m, left, right⟩
    refine ⟨m, ?_⟩
    intro u v h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact left
    · exact right

theorem holds_compactPower {edge : BinaryBuilder} {R : V → V → Prop}
    (he : DenotesBinary E R edge) (n : Nat) :
    DenotesBinary E (PathLen R n) (compactPower edge n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d env default a b ha hb
    match n with
    | 0 => exact holds_eq _ _ _ _ _ _ ha hb
    | 1 =>
      simp only [PathLen, exists_eq_left']
      exact he ha hb
    | n + 2 =>
      rw [compactPower_step edge (by omega)]
      let k := (n + 2) / 2
      have twice : DenotesBinary E (PathLen R (k + k)) (guardedDouble (compactPower edge k)) :=
        fun ha hb => (holds_guardedDouble (ih k (by unfold k; omega)) ha hb).trans
          (pathLen_add R k k _ _).symm
      dsimp only
      split
      · conv => rhs; rw [show n + 2 = k + k by unfold k; omega]
        exact twice ha hb
      · conv => rhs; rw [show n + 2 = k + k + 1 by unfold k; omega]
        unfold DenotesBinary at twice he
        unfold k at twice ⊢
        simp (disch := omega) only [appendEdge, holds_someSet, holds_both, twice, he, PathLen,
          OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]

/-- The same external number as `numeral`, using a guarded successor path
from an empty witness. Zero retains the original empty-set test. -/
def compactNumeral (n a : Nat) : UncheckedSetFormula :=
  if n = 0 then empty a else someSet fun z => both (empty z) (compactPower successor n z a)

theorem scope_compactNumeral (n : Nat) {a d : Nat} (ha : a < d) :
    Scoped d (compactNumeral n a) := by
  unfold compactNumeral
  split
  · exact scope_empty ha
  · exact (scope_someSet _ _).mpr ((scope_both _ _ _).mpr
      ⟨scope_empty (by omega), scope_compactPower scope_successor n (by omega) (by omega)⟩)

open OpenTuring.SetTheory.Arithmetic in
private theorem numeral_path (E : V → V → Prop) (n : Nat) (a : V) :
    Numeral E n a ↔ ∃ z, Empty E z ∧ PathLen (Succ E) n z a := by
  induction n generalizing a with
  | zero => simp only [Numeral, PathLen, exists_eq_right]
  | succ n ih =>
    simp only [Numeral, PathLen, ih]
    constructor
    · rintro ⟨m, ⟨z, hz, path⟩, last⟩
      exact ⟨z, hz, m, path, last⟩
    · rintro ⟨z, hz, m, path, last⟩
      exact ⟨m, ⟨z, hz, path⟩, last⟩

theorem holds_compactNumeral (n : Nat) {a : Nat} (ha : a < d) :
    holds E (compactNumeral n a) d env default ↔ OpenTuring.SetTheory.Arithmetic.Numeral E n (env a) := by
  unfold compactNumeral
  split
  · subst n
    exact holds_empty ha
  · have hs : DenotesBinary E (OpenTuring.SetTheory.Arithmetic.Succ E) successor :=
      fun ha hb => holds_successor ha hb
    have path : DenotesBinary E (PathLen (OpenTuring.SetTheory.Arithmetic.Succ E) n)
        (compactPower successor n) := holds_compactPower hs n
    unfold DenotesBinary at path
    simp (disch := omega) only [numeral_path, holds_someSet, holds_both, holds_empty, path,
      OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]

theorem holds_compactNumeral_iff_numeral (n : Nat) {a : Nat} (ha : a < d) :
    holds E (compactNumeral n a) d env default ↔ holds E (numeral n a) d env default :=
  (holds_compactNumeral n ha).trans (holds_numeral n ha).symm

end UncheckedSetFormula

/-- Scope-checked compact numeral at an existing binder level. -/
def ScopedFormula.compactNumeral (n : Nat) (x : Level d) : ScopedFormula d :=
  ⟨UncheckedSetFormula.compactNumeral n x.val d, UncheckedSetFormula.scope_compactNumeral n x.isLt⟩

theorem ScopedFormula.eval_compactNumeral {V : Type u} (E : V → V → Prop)
    (n : Nat) (x : Level d) (env : Fin d → V) :
    (compactNumeral n x).eval E env ↔ OpenTuring.SetTheory.Arithmetic.Numeral E n (env x.index) := by
  have h := (UncheckedSetFormula.eval_scoped (E := E) _
    (UncheckedSetFormula.scope_compactNumeral n x.isLt) (fun j => env j.rev) (env x.index)).trans
    (UncheckedSetFormula.holds_compactNumeral n x.isLt)
  simp only [Fin.rev_rev, extendEnv, dite_eq_left x.isLt] at h
  exact h

end OpenTuring.Logic.Membership
