module
public import OpenTuring.Logic.Membership.UncheckedSetFormula
public import OpenTuring.Store

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.Membership

universe u v

theorem eval_congr_bound {V : Type u} {E : V → V → Prop} (p : Formula) {n : Nat}
    (hp : Bound p n) {s t : Nat → V} (h : ∀ i, i < n → s i = t i) :
    eval E p s ↔ eval E p t := by
  induction p generalizing n s t with
  | bot => rfl
  | mem i j | eq i j => simp only [eval, h i hp.1, h j hp.2]
  | and p q ihp ihq => simp only [eval, ihp hp.1 h, ihq hp.2 h]
  | or p q ihp ihq => simp only [eval, ihp hp.1 h, ihq hp.2 h]
  | imp p q ihp ihq => simp only [eval, ihp hp.1 h, ihq hp.2 h]
  | all p ih =>
    change (∀ x, eval E p (pushValue s x)) ↔ ∀ x, eval E p (pushValue t x)
    apply forall_congr'
    intro x
    apply ih hp
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact h i (by omega)
  | ex p ih =>
    change (∃ x, eval E p (pushValue s x)) ↔ ∃ x, eval E p (pushValue t x)
    apply exists_congr
    intro x
    apply ih hp
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact h i (by omega)

theorem eval_allPrefix {Point : Type u} {E : Point → Point → Prop}
    {p : Formula} (h : ∀ s, eval E p s) (n : Nat) (s : Nat → Point) :
    eval E (allPrefix n p) s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih => exact fun x => ih (pushValue s x)

end OpenTuring.Logic.Membership

namespace OpenTuring.Logic.Membership.UncheckedSetFormula

universe u

/-- Read an assignment by binder level in a de Bruijn context. Values
outside that context use a fixed default. -/
def assignment {V : Type u} (depth : Nat) (env : Nat → V) (default : V) : Nat → V :=
  fun i => if i < depth then env (depth - (i + 1)) else default

theorem assignment_extend {V : Type u} (d : Nat) (env : Nat → V) (default value : V) :
    assignment (d + 1) (OpenTuring.Store.set env d value) default =
      pushValue (assignment d env default) value := by
  funext i
  cases i with
  | zero =>
    simp only [assignment, pushValue, show 0 < d + 1 by omega, ↓reduceIte,
      show d + 1 - (0 + 1) = d by omega, OpenTuring.Store.set]
  | succ n =>
    by_cases inScope : n < d
    · have hNew : n + 1 < d + 1 := by omega
      have hIndex : d + 1 - (n + 1 + 1) = d - (n + 1) := by omega
      have hOther : d - (n + 1) ≠ d := by omega
      simp only [assignment, pushValue, hNew, inScope, ↓reduceIte, hIndex, OpenTuring.Store.set, hOther]
    · have hNew : ¬n + 1 < d + 1 := by omega
      simp only [assignment, pushValue, hNew, inScope, ↓reduceIte]

theorem assignment_level {V : Type u} (d x : Nat) (env : Nat → V) (default : V) (hx : x < d) :
    assignment d env default (d - (x + 1)) = env x := by
  have hIndex : d - (x + 1) < d := by omega
  have hRepeated : d - (d - (x + 1) + 1) = x := by omega
  simp only [assignment, hIndex, ↓reduceIte, hRepeated]

def holds {V : Type u} (E : V → V → Prop) (p : UncheckedSetFormula) (d : Nat)
    (env : Nat → V) (default : V) : Prop :=
  eval E (p d) (assignment d env default)

@[simp] theorem holds_eq {V : Type u} (E : V → V → Prop) (d x y : Nat)
    (env : Nat → V) (default : V) (hx : x < d) (hy : y < d) :
    holds E (eq x y) d env default ↔ env x = env y := by
  simp only [holds, eq, eval, assignment_level d x env default hx, assignment_level d y env default hy]

@[simp] theorem holds_mem {V : Type u} (E : V → V → Prop) (d x y : Nat)
    (env : Nat → V) (default : V) (hx : x < d) (hy : y < d) :
    holds E (mem x y) d env default ↔ E (env x) (env y) := by
  simp only [holds, mem, eval, assignment_level d x env default hx, assignment_level d y env default hy]

@[simp] theorem holds_every {V : Type u} (E : V → V → Prop) (body : Nat → UncheckedSetFormula)
    (d : Nat) (env : Nat → V) (default : V) :
    holds E (every body) d env default ↔ ∀ x, holds E (body d) (d + 1) (OpenTuring.Store.set env d x) default := by
  simp only [holds, every, eval, assignment_extend]

@[simp] theorem holds_someSet {V : Type u} (E : V → V → Prop) (body : Nat → UncheckedSetFormula)
    (d : Nat) (env : Nat → V) (default : V) :
    holds E (someSet body) d env default ↔ ∃ x, holds E (body d) (d + 1) (OpenTuring.Store.set env d x) default := by
  simp only [holds, someSet, eval, assignment_extend]

variable {V : Type u} {E : V → V → Prop} {d : Nat} {env : Nat → V} {default : V}

theorem holds_falsity : holds E falsity d env default ↔ False := Iff.rfl
theorem holds_both (p q : UncheckedSetFormula) :
    holds E (both p q) d env default ↔ holds E p d env default ∧ holds E q d env default := Iff.rfl
theorem holds_either (p q : UncheckedSetFormula) :
    holds E (either p q) d env default ↔ holds E p d env default ∨ holds E q d env default := Iff.rfl
theorem holds_implies (p q : UncheckedSetFormula) :
    holds E (implies p q) d env default ↔ (holds E p d env default → holds E q d env default) := Iff.rfl
theorem holds_neg (p : UncheckedSetFormula) :
    holds E (neg p) d env default ↔ ¬holds E p d env default := Iff.rfl
theorem holds_iff (p q : UncheckedSetFormula) :
    holds E (iff p q) d env default ↔ (holds E p d env default ↔ holds E q d env default) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theorem holds_allOf (ps : List UncheckedSetFormula) :
    holds E (allOf ps) d env default ↔ ∀ p ∈ ps, holds E p d env default := by
  induction ps with
  | nil => simp [allOf, holds_neg, holds_falsity]
  | cons p ps ih => simp [allOf, holds_both, ih]

theorem holds_anyOf (ps : List UncheckedSetFormula) :
    holds E (anyOf ps) d env default ↔ ∃ p ∈ ps, holds E p d env default := by
  induction ps with
  | nil => simp [anyOf, holds_falsity]
  | cons p ps ih => simp [anyOf, holds_either, ih]

/-- A finite disjunction indexed by any carrier universe. -/
theorem holds_anyOf_map {A : Type v} (xs : List A) (f : A → UncheckedSetFormula) :
    holds E (anyOf (xs.map f)) d env default ↔ ∃ a ∈ xs, holds E (f a) d env default := by
  rw [holds_anyOf]
  constructor
  · rintro ⟨p, member, truth⟩
    obtain ⟨a, indexMember, rfl⟩ := List.mem_map.mp member
    exact ⟨a, indexMember, truth⟩
  · rintro ⟨a, member, truth⟩
    exact ⟨f a, List.mem_map.mpr ⟨a, member, rfl⟩, truth⟩

theorem holds_eachIn (domain : Nat) (body : Nat → UncheckedSetFormula) (hd : domain < d) :
    holds E (eachIn domain body) d env default ↔
      ∀ x, E x (env domain) → holds E (body d) (d + 1) (OpenTuring.Store.set env d x) default := by
  simp (disch := omega) only [eachIn, holds_every, holds_implies, holds_mem, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]

theorem holds_someIn (domain : Nat) (body : Nat → UncheckedSetFormula) (hd : domain < d) :
    holds E (someIn domain body) d env default ↔
      ∃ x, E x (env domain) ∧ holds E (body d) (d + 1) (OpenTuring.Store.set env d x) default := by
  simp (disch := omega) only [someIn, holds_someSet, holds_both, holds_mem, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]

/-- Reuse builder semantics with an ordinary de Bruijn assignment. -/
theorem eval_levels (p : UncheckedSetFormula) (h : Bound (p d) d) :
    eval E (p d) env ↔ holds E p d (fun i => env (d - (i + 1))) default := by
  apply eval_congr_bound (p d) h
  intro i hi
  simp only [assignment, hi, ↓reduceIte, show d - (d - (i + 1) + 1) = i by omega]

end OpenTuring.Logic.Membership.UncheckedSetFormula
