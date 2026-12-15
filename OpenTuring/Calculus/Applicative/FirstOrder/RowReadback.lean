module
public import OpenTuring.Calculus.Applicative.RowAlgebra
public import OpenTuring.Calculus.Applicative.FirstOrder.QuotientReadback

/-! Optional passage from guarded rows to readback on the positive domain.
The client supplies the raw diagonal equation, not a congruence rule for zero
or for witnesses. Ordinary rows suffice to replace both zero arguments by the
derived base and express the result using the tester of the positive algebra.
No set theory, arithmetic model or first-order proof backend is needed. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.RowAlgebra
variable {A : Type u} [Zero A]

/-- The two argument positions occupied by zero in the raw equation are
occupied by the positive base in the normalized equation. -/
def Primitive.diagonalLeft (s : Primitive A) (z f x : A) : A :=
  let first := s.header (s.app f (s.app (s.imp f f) z))
  let second := s.header (s.app f (s.app (s.app (s.app f first) f) z))
  s.app (s.app first (s.app f second)) (s.app f x)

def RawDiagonal (s : Primitive A) (P : A → Prop) (R : A → A → Prop) : Prop :=
  ∀ f x, P f → P x → R (s.diagonalLeft 0 f x) (s.app (s.imp f f) (s.header x))

variable [One A] {s : Primitive A} {P : A → Prop} {R : A → A → Prop}
variable [rows : OrdinaryRows s P R]
include rows

/-- Normalize one guarded instance. Both replacements use the special
zero-argument theorem; ordinary argument congruence only sees positive codes. -/
theorem diagonal_eqn (raw : RawDiagonal s P R) {f x : A} (hf : P f) (hx : P x) :
    Eqn s P R (s.diagonalLeft s.base f x) (s.app (s.imp f f) (s.header x)) := by
  have first := header_congr (argument_congr
    (argument_zero (s := s) (R := R) (rows.imp_positive f f)) hf)
  have applied := (argument_congr first hf).apply hf
  have second := header_congr (argument_congr applied.zero_to_base hf)
  have changed := (application_congr first (argument_congr second hf)).apply (rows.app_left f x hf)
  exact changed.symm.trans ⟨changed.positive, rows.app_left _ _ (rows.imp_positive f f), raw f x hf hx⟩

def readbackOperations : FirstOrder.Operations (Positive P) where
  toSignature := signature (s := s) (P := P) (R := R)
  base := ⟨s.base, base_positive (R := R)⟩
  header x := ⟨s.header x.val, rows.imp_positive 0 x.val⟩

theorem readback_laws (raw : RawDiagonal s P R) :
    FirstOrder.ReadbackLaws (readbackOperations (s := s) (P := P) (R := R))
      (positiveRelation (P := P) (R := R)) where
  header x y := (final_tester_law (s := s) (R := R) y.property x.property).symm.relation
  retrieval x := (base_retrieves (s := s) (R := R) x.property).relation
  diagonal f x := by
    let ops := readbackOperations (s := s) (P := P) (R := R)
    let w := ops.argument f f
    have tester := final_tester_law (s := s) (R := R)
      (ops.sample f w).property (ops.initial f w).property
    exact ((tester.apply (ops.app f x).property).trans (diagonal_eqn raw f.property x.property)).relation

end OpenTuring.Calculus.Applicative.RowAlgebra
