module
public import OpenTuring.Logic.SetScope
public import OpenTuring.ClassicalProof.Arithmetic.Syntax

/-! Uniform translation of named arithmetic into membership formulas with a
finite tuple of interpretation parameters. The operation templates are
syntax, and their scope requirements are checked independently of semantics.
-/
@[expose] public section
namespace OpenTuring.Logic.Membership.ArithmeticTranslation
open UncheckedSetFormula
open OpenTuring.ClassicalProof

structure Templates (k : Nat) where
  domain : (Fin k → Nat) → Nat → UncheckedSetFormula
  zero : (Fin k → Nat) → Nat → UncheckedSetFormula
  succ : (Fin k → Nat) → Nat → Nat → UncheckedSetFormula
  add : (Fin k → Nat) → Nat → Nat → Nat → UncheckedSetFormula
  mul : (Fin k → Nat) → Nat → Nat → Nat → UncheckedSetFormula

structure Templates.Scoped (ops : Templates k) : Prop where
  domain : ∀ {d} (ps : Fin k → Nat), (∀ i, ps i < d) → ∀ {x}, x < d →
    UncheckedSetFormula.Scoped d (ops.domain ps x)
  zero : ∀ {d} (ps : Fin k → Nat), (∀ i, ps i < d) → ∀ {x}, x < d →
    UncheckedSetFormula.Scoped d (ops.zero ps x)
  succ : ∀ {d} (ps : Fin k → Nat), (∀ i, ps i < d) → ∀ {x y}, x < d → y < d →
    UncheckedSetFormula.Scoped d (ops.succ ps x y)
  add : ∀ {d} (ps : Fin k → Nat), (∀ i, ps i < d) → ∀ {x y z}, x < d → y < d → z < d →
    UncheckedSetFormula.Scoped d (ops.add ps x y z)
  mul : ∀ {d} (ps : Fin k → Nat), (∀ i, ps i < d) → ∀ {x y z}, x < d → y < d → z < d →
    UncheckedSetFormula.Scoped d (ops.mul ps x y z)

namespace Templates
variable (ops : Templates k)

def term (ps : Fin k → Nat) (vars : Nat → Nat) : PATerm → Nat → UncheckedSetFormula
  | .var i, out => eq (vars i) out
  | .zero, out => ops.zero ps out
  | .succ t, out => someSet fun x => both (term ps vars t x) (ops.succ ps x out)
  | .add a b, out => someSet fun x => someSet fun y =>
    both (term ps vars a x) (both (term ps vars b y) (ops.add ps x y out))
  | .mul a b, out => someSet fun x => someSet fun y =>
    both (term ps vars a x) (both (term ps vars b y) (ops.mul ps x y out))

def formula (ps : Fin k → Nat) (vars : Nat → Nat) : PAFormula → UncheckedSetFormula
  | .bot => falsity
  | .eq a b => someSet fun x => someSet fun y =>
    both (term ops ps vars a x) (both (term ops ps vars b y) (eq x y))
  | .and p q => both (formula ps vars p) (formula ps vars q)
  | .or p q => either (formula ps vars p) (formula ps vars q)
  | .imp p q => implies (formula ps vars p) (formula ps vars q)
  | .all x p => every fun a => implies (ops.domain ps a)
    (formula ps (Function.update vars x a) p)
  | .ex x p => someSet fun a => both (ops.domain ps a)
    (formula ps (Function.update vars x a) p)

theorem term_scoped (scope : ops.Scoped) (t : PATerm) {d out : Nat}
    (ps : Fin k → Nat) (params : ∀ i, ps i < d) (vars : Nat → Nat)
    (variables : ∀ i, t.hasVar i = true → vars i < d) (output : out < d) :
    UncheckedSetFormula.Scoped d (ops.term ps vars t out) := by
  induction t generalizing d out with
  | var i => exact scope_eq (variables i (by simp [PATerm.hasVar])) output
  | zero => exact scope.zero ps params output
  | succ t ih =>
    exact ⟨ih (fun i => Nat.lt_succ_of_lt (params i))
        (fun i hi => Nat.lt_succ_of_lt (variables i hi)) (Nat.lt_succ_self d),
      scope.succ ps (fun i => Nat.lt_succ_of_lt (params i))
        (Nat.lt_succ_self d) (Nat.lt_succ_of_lt output)⟩
  | add a b ha hb | mul a b ha hb =>
    have first : ∀ i, a.hasVar i = true → vars i < d+2 := fun i hi =>
      by have := variables i (by simp [PATerm.hasVar,hi]); omega
    have second : ∀ i, b.hasVar i = true → vars i < d+2 := fun i hi =>
      by have := variables i (by simp [PATerm.hasVar,hi]); omega
    have pp : ∀ i, ps i < d+2 := fun i => by have := params i; omega
    refine ⟨ha pp first (by omega), hb pp second (by omega), ?_⟩
    first
    | exact scope.add ps pp (by omega) (by omega) (by omega)
    | exact scope.mul ps pp (by omega) (by omega) (by omega)

theorem formula_scoped (scope : ops.Scoped) (p : PAFormula) {d : Nat}
    (ps : Fin k → Nat) (params : ∀ i, ps i < d) (vars : Nat → Nat)
    (variables : ∀ i, p.hasFree i = true → vars i < d) :
    UncheckedSetFormula.Scoped d (ops.formula ps vars p) := by
  induction p generalizing d vars with
  | bot => exact scope_falsity d
  | eq a b =>
    have pp : ∀ i, ps i < d+2 := fun i => by have := params i; omega
    refine ⟨ops.term_scoped scope a ps pp vars ?_ (by omega),
      ops.term_scoped scope b ps pp vars ?_ (by omega), scope_eq (by omega) (by omega)⟩
    · intro i hi
      have := variables i (by simp [PAFormula.hasFree,hi])
      omega
    · intro i hi
      have := variables i (by simp [PAFormula.hasFree,hi])
      omega
  | and p q hp hq | or p q hp hq | imp p q hp hq =>
    exact ⟨hp params vars (fun i hi => variables i (by simp [PAFormula.hasFree,hi])),
      hq params vars (fun i hi => variables i (by simp [PAFormula.hasFree,hi]))⟩
  | all x p ih | ex x p ih =>
    refine ⟨scope.domain ps (fun i => Nat.lt_succ_of_lt (params i)) (Nat.lt_succ_self d),
      ih (fun i => Nat.lt_succ_of_lt (params i)) (Function.update vars x d) ?_⟩
    intro i hi
    by_cases same : i = x
    · subst i
      simp
    · rw [Function.update_of_ne same]
      have before := variables i (by simp [PAFormula.hasFree,Ne.symm same,hi])
      omega

end Templates
end OpenTuring.Logic.Membership.ArithmeticTranslation
