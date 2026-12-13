module
public import OpenTuring.Calculus.CGB2.Named.Semantics
public import OpenTuring.Calculus.SevenHead.Internal.CGB2Recode
public import OpenTuring.Calculus.SevenHead.Internal.Quote
public import OpenTuring.Arithmetic.FunctionNumerals
open OpenTuring.Encoding.Pairing

@[expose] public section

namespace OpenTuring.Calculus.CGB2.Named.Tait
open OpenTuring.ClassicalProof.Named
open OpenTuring.Internal OpenTuring.Internal.Tait
open OpenTuring.Calculus.CGB2.Primitive
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The ordinary named AST in the source four-tag convention. -/
noncomputable def sourceCode : FOFormula → Nat
  | .bot => 1
  | .eq x y => eqc x y
  | .mem x y => mem x y
  | .imp p q => imp (sourceCode p) (sourceCode q)
  | .all x p => all x (sourceCode p)

/-- Pure membership formulas with syntactically distinct atomic labels. -/
def Supported : FOFormula → Prop
  | .bot => True
  | .eq _ _ => False
  | .mem x y => x ≠ y
  | .imp p q => Supported p ∧ Supported q
  | .all _ p => Supported p

/-- A positive membership atom is the negation of the native negative atom. -/
def primitive : FOFormula → Formula
  | .bot => .F
  | .eq _ _ => .F
  | .mem x y => .I (.N (OpenTuring.ClassicalProof.CGB2Iso.sw x) (OpenTuring.ClassicalProof.CGB2Iso.sw y)) .F
  | .imp p q => .I (primitive p) (primitive q)
  | .all x p => .Q (OpenTuring.ClassicalProof.CGB2Iso.sw x) (primitive p)

theorem sourceCode_nonzero (p : FOFormula) : sourceCode p ≠ 0 := by
  induction p with
  | bot => simp [sourceCode]
  | eq | mem | all => simp [sourceCode,eqc,mem,all]
  | imp p q hp _ => exact fun h => hp ((CGB2Recode.imp_zero_iff _ _).mp h).1

theorem ofNat_nat (n : Nat) [n.AtLeastTwo] :
    @OfNat.ofNat Nat n (@instOfNatAtLeastTwo Nat n (Arithmetic.natCast Nat) _) = n :=
  Arithmetic.natCast_nat n

private theorem node_native (tag a b : Nat) : CGB2Recode.node tag a b = 4 * OpenTuring.Encoding.Pairing.Cantor.pair a b + tag := by
  simp only [CGB2Recode.node, cantor_nat, Arithmetic.natCast_nat, ofNat_nat]

theorem primitive_pure {p : FOFormula} (supported : Supported p) : (primitive p).Pure := by
  induction p with
  | bot | eq | mem => trivial
  | imp p q hp hq => exact ⟨hp supported.1,hq supported.2⟩
  | all _ p hp => exact hp supported

theorem primitive_separated {p : FOFormula} (supported : Supported p) : OpenTuring.Calculus.CGB2.Named.Separated (primitive p) := by
  induction p with
  | bot | eq => trivial
  | mem x y => exact ⟨fun h => supported (OpenTuring.ClassicalProof.CGB2Iso.sw_inj h),trivial⟩
  | imp p q hp hq => exact ⟨hp supported.1,hq supported.2⟩
  | all _ p hp => exact hp supported

theorem primitive_code {p : FOFormula} (supported : Supported p) :
    CGB2Recode.recode (sourceCode p) = OpenTuring.ClassicalProof.CGB2Iso.sw (primitive p).code := by
  induction p with
  | bot => simp only [sourceCode,CGB2Recode.recode_one,primitive,Formula.code,OpenTuring.ClassicalProof.CGB2Iso.sw_two,ofNat_nat]
  | eq => exact supported.elim
  | mem x y =>
    have nz : x ≠ 0 ∨ y ≠ 0 := by
      by_cases hx : x = 0
      · exact .inr (by intro hy; exact supported (hx.trans hy.symm))
      · exact .inl hx
    rw [sourceCode,CGB2Recode.recode_mem nz]
    simp only [node_native,primitive,Formula.code,OpenTuring.ClassicalProof.CGB2Iso.sw_cI_sw,OpenTuring.ClassicalProof.CGB2Iso.sw_cM_sw,
      OpenTuring.ClassicalProof.CGB2Iso.sw_two,OpenTuring.ClassicalProof.CGB2Iso.sw_invol,OpenTuring.ClassicalProof.Named.cI,OpenTuring.ClassicalProof.Named.cM,ofNat_nat]
  | imp p q hp hq =>
    rw [sourceCode,CGB2Recode.recode_imp (Or.inl (sourceCode_nonzero p)),node_native,
      hp supported.1,hq supported.2]
    simp only [primitive,Formula.code,OpenTuring.ClassicalProof.CGB2Iso.sw_cI_sw,OpenTuring.ClassicalProof.Named.cI]
  | all x p hp =>
    rw [sourceCode,CGB2Recode.recode_all,node_native,hp supported]
    simp only [primitive,Formula.code,OpenTuring.ClassicalProof.CGB2Iso.sw_cQ_sw,OpenTuring.ClassicalProof.CGB2Iso.sw_invol,OpenTuring.ClassicalProof.Named.cQ]

theorem primitive_meaning {V : Type*} (E : V → V → Prop) {p : FOFormula}
    (supported : Supported p) (s : Nat → V) :
    OpenTuring.Calculus.CGB2.Named.Semantics.eval E (OpenTuring.Calculus.CGB2.Named.named (primitive p)) s ↔ OpenTuring.Calculus.CGB2.Named.Semantics.eval E p s := by
  classical
  induction p generalizing s with
  | bot => rfl
  | eq => exact supported.elim
  | mem x y => simp [primitive,OpenTuring.Calculus.CGB2.Named.named,OpenTuring.ClassicalProof.CGB2Iso.sw_invol,OpenTuring.Calculus.CGB2.Named.Semantics.eval]
  | imp p q hp hq => exact imp_congr (hp supported.1 s) (hq supported.2 s)
  | all x p hp =>
    simp only [primitive,OpenTuring.Calculus.CGB2.Named.named,OpenTuring.ClassicalProof.CGB2Iso.sw_invol,OpenTuring.Calculus.CGB2.Named.Semantics.eval]
    exact forall_congr' fun v => hp supported _

theorem primitive_free {p : FOFormula} (supported : Supported p) (x : Nat) :
    (OpenTuring.Calculus.CGB2.Named.named (primitive p)).hasFree x = p.hasFree x := by
  induction p with
  | bot => rfl
  | eq => exact supported.elim
  | mem => simp [primitive,OpenTuring.Calculus.CGB2.Named.named,FOFormula.hasFree,OpenTuring.ClassicalProof.CGB2Iso.sw_invol]
  | imp p q hp hq => simp only [primitive,OpenTuring.Calculus.CGB2.Named.named,FOFormula.hasFree,hp supported.1,hq supported.2]
  | all a p hp => simp only [primitive,OpenTuring.Calculus.CGB2.Named.named,OpenTuring.ClassicalProof.CGB2Iso.sw_invol,FOFormula.hasFree,hp supported]

/-- The standard named compiler and the internal source-code recoder have
actual native proofs of both implications. -/
theorem compilation {p : FOFormula} (supported : Supported p) :
    OpenTuring.ClassicalProof.Named.CGB2Proof (OpenTuring.ClassicalProof.Named.cI (CGB2Recode.recode (sourceCode p)) (toCGB2 (OpenTuring.Calculus.CGB2.Named.named (primitive p)))) ∧
    OpenTuring.ClassicalProof.Named.CGB2Proof (OpenTuring.ClassicalProof.Named.cI (toCGB2 (OpenTuring.Calculus.CGB2.Named.named (primitive p))) (CGB2Recode.recode (sourceCode p))) := by
  rw [primitive_code supported]
  exact OpenTuring.Calculus.CGB2.Named.raw_compilation (primitive p) (primitive_pure supported) (primitive_separated supported)

@[simp] theorem source_not (p : FOFormula) : sourceCode p.not = cneg (sourceCode p) := rfl
@[simp] theorem source_and (p q : FOFormula) : sourceCode (.and p q) = cand (sourceCode p) (sourceCode q) := rfl
@[simp] theorem source_iff (p q : FOFormula) : sourceCode (.iff p q) = ciff (sourceCode p) (sourceCode q) := rfl
@[simp] theorem source_ex (x : Nat) (p : FOFormula) : sourceCode (.ex x p) = cex x (sourceCode p) := rfl

end OpenTuring.Calculus.CGB2.Named.Tait
