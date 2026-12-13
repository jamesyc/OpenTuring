module
public import OpenTuring.Calculus.RelationEquations.Guarded.Relabel
public import OpenTuring.Theory.I3.GuardedConsistency
@[expose] public section

open OpenTuring.Theory.I3

open OpenTuring

open OpenTuring.Rewriting
open OpenTuring.Encoding.Words

namespace I3_276.Calculus

open OpenTuring.Calculus.RelationEquations.Guarded.Templates

/-- A permutation on the entire signature, including unused symbols. -/
def tag (arity k : Nat) : Nat :=
  if arity = 0 then (if k = 5 then 4 else if k = 4 then 5 else k)
  else if arity = 1 then (if k = 1 then 0 else if k = 0 then 1 else k)
  else k

@[simp] theorem tag_twice (a k : Nat) : tag a (tag a k) = k := by
  unfold tag
  split <;> split <;> simp_all <;> repeat' split <;> simp_all

theorem tag_guard (a k : Nat) : 3 ≤ tag a k ↔ 3 ≤ k := by
  unfold tag
  by_cases h : a = 0 <;> by_cases j : a = 1 <;> by_cases k5 : k = 5 <;>
    by_cases k4 : k = 4 <;> by_cases k1 : k = 1 <;> by_cases k0 : k = 0 <;> simp_all

open OpenTuring.Calculus.RelationEquations.Guarded

abbrev term := Relabel.term tag
abbrev pattern := Relabel.pattern tag

@[simp] theorem term_twice (t : RawTerm) : term (term t) = t :=
  Relabel.term_inverse tag_twice t

@[simp] theorem pattern_twice (p : Pattern) : pattern (pattern p) = p :=
  Relabel.pattern_inverse tag_twice p

abbrev guarded_iff := Relabel.guarded_iff tag tag_guard
abbrev instantiate_relabel := Relabel.instantiate_relabel tag
abbrev term_fill := Relabel.term_fill tag

def permutation (arity : Nat) : Equiv.Perm Nat :=
  ⟨tag arity, tag arity, tag_twice arity, tag_twice arity⟩

def relabeledEquations := equations.map (Relabel.equation tag)

theorem relabeled_derivation_iff (s t : RawTerm) :
    OpenTuring.Calculus.RelationEquations.Guarded.DerivesFrom relabeledEquations (term s) (term t) ↔
      OpenTuring.Equational.Derives s t :=
  Relabel.derives_iff permutation tag_guard equations s t

/-- Calibration of the relabeled ten-equation calculus when its variables
are independently instantiable. -/
theorem relabeled_underivability_iff_consistency :
    (¬ OpenTuring.Calculus.RelationEquations.Guarded.DerivesFrom relabeledEquations (.app 1 []) (.app 0 [])) ↔
      OpenTuring.Theory.I3.ZFCI3Consistent := by
  simpa [tag] using (not_congr (relabeled_derivation_iff (.app 1 []) (.app 0 []))).trans
    OpenTuring.Equational.guarded_underivability_iff_consistency

end I3_276.Calculus
