module
public import OpenTuring.Calculus.GuardedHull.Native
public import OpenTuring.Calculus.CGB2.Semantics.Freshness
public import Mathlib.SetTheory.ZFC.Basic

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.Native
open OpenTuring.Calculus.CGB2 OpenTuring.Calculus.CGB2.Semantics
open OpenTuring.Store (set)

abbrev Universe := ZFSet.{0}

abbrev Assignment := Nat → Universe

/-- Allow the membership test to depend on the assignment. Quantification
still changes just the named coordinate. -/
def evaluate (contents : Assignment → Universe → Universe) :
    Primitive.Formula → Assignment → Prop
  | .F, _ => False
  | .I p q, s => evaluate contents p s → evaluate contents q s
  | .Q i p, s => ∀ v, evaluate contents p (set s i v)
  | .N y x, s => s x ∉ contents s (s y)
  | .E x y, s => s x ≠ s y

/-- An encoded hull must have stable contents. The subset test can
query a different assignment for each potential member. -/
structure Interpretation where
  contents : Assignment → Universe → Universe
  encode : Universe → Universe
  next : Universe → Universe
  repr : ∀ s c, contents s (encode c) = c
  bound : ∀ (t : Universe → Assignment) x z,
    (∀ w, w ∈ contents (t w) x → w ∈ contents (t w) z) → x ∈ next z
  localAt : ∀ i, (∀ s v, contents (set s i v) = contents s) ∨
    ∀ s, ¬evaluate contents (decode i) s

def ordinary : Interpretation where
  contents _ := id
  encode := id
  next := ZFSet.powerset
  repr _ _ := rfl
  bound _ _ _ h := ZFSet.mem_powerset.mpr fun _ => h _
  localAt _ := .inl fun _ _ => rfl

variable (I : Interpretation)

def reads (s : Assignment) (n : Nat) := evaluate I.contents (decode n) s

def Valid (n : Nat) := ∀ s, reads I s n

theorem read_imp (s : Assignment) (p q : Nat) :
    reads I s (cI p q) ↔ (reads I s p → reads I s q) := by
  rw [reads, decode_implication]; rfl

theorem read_all (s : Assignment) (d p : Nat) :
    reads I s (cQ d p) ↔ ∀ v, reads I (set s d v) p := by
  rw [reads, decode_quantifier]; rfl

theorem read_mem (s : Assignment) (x y : Nat) :
    reads I s (cM x y) ↔ s x ∉ I.contents s (s y) := by
  rw [reads, decode_membership]; rfl

theorem read_ne (s : Assignment) (x y : Nat) :
    reads I s (cE x y) ↔ s x ≠ s y := by
  rw [reads, decode_inequality]; exact ne_comm

theorem read_false (s : Assignment) : reads I s cF ↔ False := by
  rw [reads, decode_falsum]; rfl

end OpenTuring.Calculus.GuardedHull.Native
