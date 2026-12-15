module
public import OpenTuring.Arithmetic.Interpretation.NumeralAddition

/-! Positive order calculations for guarded interpreted numerals.
A strict comparison is certified by a difference witness and two already
checked addition calculations, all inside the ambient coded proof system. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation.NumeralPrinter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open OpenTuring.FirstOrder.InternalQuantifiers
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment
open scoped OpenTuring.Arithmetic.Interpretation.ProofTactics
variable {Target : Language} [Target.Encodable] [Target.LORDefinable]

structure OrderFacts (ι : Interp Target) (P : Semisentence Target 1)
    (U : Theory Target) : Prop where
  positive : U ⊢ “∀ e a d o y z, !P a → !P d → !ι.one e o →
    !ι.add e d a y → !ι.add e y o z → !ι.lt e a z”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable [OpenTuring.FirstOrder.RelationalLanguage Target V]
variable (ι : Interp Target)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := Target)
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := Target)

noncomputable def lessThanCode (marker n m : V) : V :=
  ^∀ ^∀ imp Target (subst Target (^#1 ∷ 0) (valueCode ι marker n))
    (imp Target (subst Target (^#0 ∷ 0) (valueCode ι marker m))
      (subst Target (marker ∷ ^#1 ∷ ^#0 ∷ 0) (tq ι.lt : V)))

instance lessThanCode_definable :
    𝚺ᴬ₁-Function₃ (lessThanCode ι : V → V → V → V) := by
  unfold lessThanCode
  definability

noncomputable def lessThanFormula (marker : Bootstrapping.Term V Target) (n m : V) :
    Bootstrapping.Formula V Target :=
  ∀¹ ∀¹ ((gr ι marker (𝕹 n)).subst ![#'1] 🡒
    (gr ι marker (𝕹 m)).subst ![#'0] 🡒
    (⌜ι.lt⌝ : Bootstrapping.Semiformula V Target 3).subst ![cl marker,#'1,#'0])

theorem lessThanFormula_val (marker : Bootstrapping.Term V Target) (n m : V) :
    (lessThanFormula ι marker n m).val = lessThanCode ι marker.val n m := by
  simp [lessThanFormula,lessThanCode,valueCode,tmpl_val]

@[simp] theorem lessThanFormula_shift (marker : Bootstrapping.Term V Target) (n m : V) :
    (lessThanFormula ι marker n m).shift = lessThanFormula ι marker.shift n m := by
  simp [lessThanFormula,Bootstrapping.Semiformula.shift_substs]

variable {ι} {P : Semisentence Target 1} {U : Theory Target} [U.Δ₁]

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
theorem prop_lessThan {T : InternalTheory V Target}
    {O Y D A B PA PD F S R : Bootstrapping.Formula V Target}
    (first : T ⊢ A 🡒 PA) (difference : T ⊢ D 🡒 PD)
    (sum : T ⊢ D 🡒 A 🡒 Y 🡒 F) (successor : T ⊢ Y 🡒 O 🡒 B 🡒 S)
    (law : T ⊢ PA 🡒 PD 🡒 O 🡒 F 🡒 S 🡒 R) :
    T ⊢ O 🡒 Y 🡒 D 🡒 A 🡒 B 🡒 R := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  have o : [B,A,D,Y,O] ⊢[T] O := Entailment.FiniteContext.by_axm (by simp)
  have y : [B,A,D,Y,O] ⊢[T] Y := Entailment.FiniteContext.by_axm (by simp)
  have d : [B,A,D,Y,O] ⊢[T] D := Entailment.FiniteContext.by_axm (by simp)
  have a : [B,A,D,Y,O] ⊢[T] A := Entailment.FiniteContext.by_axm₁
  have b : [B,A,D,Y,O] ⊢[T] B := Entailment.FiniteContext.by_axm₀
  exact Entailment.FiniteContext.of' law ⨀ (Entailment.FiniteContext.of' first ⨀ a) ⨀
    (Entailment.FiniteContext.of' difference ⨀ d) ⨀ o ⨀
    (Entailment.FiniteContext.of' sum ⨀ d ⨀ a ⨀ y) ⨀
    (Entailment.FiniteContext.of' successor ⨀ y ⨀ o ⨀ b)

theorem lessThan (predicates : PredicateFacts ι P U)
    (existence : ExistenceFacts ι P U) (functions : FunctionFacts ι P U)
    (additionFacts : AdditionFacts ι P U) (facts : OrderFacts ι P U)
    (marker : Bootstrapping.Term V Target) {n m : V} (less : n < m) :
    U.internalize V ⊢ lessThanFormula ι marker n m := by
  let d := m - (n + 1)
  have decomposition : m = d + n + 1 := by
    simpa [d,add_assoc] using (sub_add_self_of_le (succ_le_iff_lt.mpr less)).symm
  unfold lessThanFormula
  rw [decomposition]
  apply TProof.all₂!
  nrm
  refine ?_ ⨀ exists_value predicates existence marker.shift.shift d
  unfold valueFormula
  apply exs_imp!
  nrm
  refine ?_ ⨀ exists_value predicates existence marker.shift.shift.shift (d+n)
  unfold valueFormula
  apply exs_imp!
  nrm
  refine ?_ ⨀ exists_value predicates existence marker.shift.shift.shift.shift 1
  unfold valueFormula
  apply exs_imp!
  nrm
  have first := TProof.specialize!
    (predicate predicates marker.shift.shift.shift.shift.shift n) (&'4)
  have difference := TProof.specialize!
    (predicate predicates marker.shift.shift.shift.shift.shift d) (&'2)
  have sum := TProof.specialize₃!
    (addition predicates functions additionFacts marker.shift.shift.shift.shift.shift d n)
    (&'1) (&'4) (&'2)
  have successor := TProof.specialize₃!
    (addition predicates functions additionFacts marker.shift.shift.shift.shift.shift (d+n) 1)
    (&'3) (&'0) (&'1)
  nrm at first difference sum successor
  have law₁ := TProof.specialize!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.positive)
    marker.shift.shift.shift.shift.shift
  simp only [Bootstrapping.Semiformula.substs_all] at law₁
  have law₂ := TProof.specialize! law₁ (&'4)
  simp only [Bootstrapping.Semiformula.substs_all] at law₂
  have law := TProof.specialize₄! law₂ (&'3) (&'1) (&'0) (&'2)
  simp [Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] at law
  simp only [Sentence.typed_quote_def] at first difference sum successor ⊢
  exact prop_lessThan first difference sum successor law

end OpenTuring.Arithmetic.Interpretation.NumeralPrinter
