module
public import OpenTuring.Encoding.Histories.TraceFormula
public import OpenTuring.Encoding.Histories.TraceEquations
public import OpenTuring.Encoding.Lists.MemberDefinability
public import OpenTuring.Calculus.SevenHead.Internal.Model

open OpenTuring.Encoding.Histories (modelTrace traceFormula traceFormula_defined)
open OpenTuring.Encoding.Lists (memberFormula memberFormula_defined modelMember)
@[expose] public section
/-! # The machine's calculus in arithmetic models

The machine's axiom templates and proof rules have Σ₁ definitions over the
same code constructors used by the compiler. The provability predicate `D`
says that a trace of these rules contains the requested code. -/
namespace OpenTuring.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal (imp mem eqc all codes cantor impDef memDef eqcDef allDef negDef exDef cneg cex)

/-! ## The rule over the machine's codes -/

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The axiom templates over the machine's codes. -/
def cAxiom (n : M) : Prop := ∃ a d h u : M,
  n = 0 ∨ n = (codes (V := M)).head6 d a h ∨ n = (codes (V := M)).head5 d h ∨ n = (codes (V := M)).head4 h d a ∨
  n = (codes (V := M)).head3 h d a ∨ n = (codes (V := M)).head2 d a h ∨ n = (codes (V := M)).head1 d h ∨
  (u ≤ d ∧ n = (codes (V := M)).rho8 d a h u) ∨ (a ≠ d ∧ a ≠ h ∧ n = (codes (V := M)).bundle h d a)

/-- One trace step: an axiom, modus ponens, or generalization from earlier entries. -/
def cRule (r xs : M) : Prop :=
  cAxiom r ∨ (∃ b, modelMember b xs ∧ modelMember (imp b r) xs) ∨
  (∃ i b, modelMember b xs ∧ r = all i b)

end

/-! ## Σ1 definitions -/

def head1Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y d h. ∃ u, !allDef u d h ∧ ∃ e, !exDef e d u ∧ !impDef y e h”
def head2Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y d a h. ∃ u, !allDef u a h ∧ ∃ v, !allDef v d u ∧ ∃ w, !allDef w d h ∧
    ∃ z, !allDef z a w ∧ !impDef y v z”
def head3Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y h d a. ∃ p, !memDef p h d ∧ ∃ q, !eqcDef q h a ∧ ∃ r, !memDef r a d ∧
    ∃ s, !impDef s q r ∧ !impDef y p s”
def head4Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y h d a. ∃ p, !eqcDef p h d ∧ ∃ q, !memDef q a h ∧ ∃ r, !memDef r a d ∧
    ∃ s, !impDef s q r ∧ !impDef y p s”
def head5Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y d h. ∃ q, !eqcDef q h d ∧ !exDef y d q”
def head6Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y d a h. ∃ p, !allDef p d a ∧ ∃ i, !impDef i a h ∧ ∃ q, !allDef q d i ∧
    ∃ r, !allDef r d h ∧ ∃ s, !impDef s q r ∧ !impDef y p s”
def matrixOnMembersDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y a d. ∃ m, !memDef m d a ∧ ∃ i, !impDef i m a ∧ !allDef y d i”

def witnessesCoveredDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y a d. ∃ inside, !matrixOnMembersDef inside a d ∧
    ∃ implication, !impDef implication inside a ∧ !allDef y d implication”

/-- The arithmetic graph of Appendix A's closure clause K. -/
def hullClosedDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y a d h. ∃ r, !witnessesCoveredDef r a d ∧
    ∃ mh, !memDef mh a h ∧ ∃ md, !memDef md a d ∧ ∃ sub, !impDef sub mh md ∧
    ∃ s, !allDef s a sub ∧ ∃ cover, !impDef cover s r ∧ ∃ l, !allDef l h cover ∧
    ∃ j, !impDef j l a ∧ ∃ u, !allDef u h j ∧
    ∃ m, !memDef m d a ∧ ∃ n, !negDef n m ∧ ∃ k, !impDef k u n ∧ !allDef y d k”

def quantifiedGateDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y a d h. ∃ covered, !witnessesCoveredDef covered a d ∧
    ∃ closed, !hullClosedDef closed a d h ∧ ∃ obstruction, !negDef obstruction closed ∧
    ∃ body, !impDef body covered obstruction ∧ !allDef y a body”

def bundleDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y a b c. ∃ e, !eqcDef e a b ∧ ∃ ae, !allDef ae c e ∧ ∃ ve, !impDef ve e ae ∧
    ∃ m, !memDef m a b ∧ ∃ am, !allDef am c m ∧ ∃ vm, !impDef vm m am ∧
    ∃ q, !quantifiedGateDef q c b a ∧ ∃ j, !impDef j vm q ∧
    ∃ k, !impDef k ve j ∧ !impDef y k 1”
def rho8Def : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y d a h u. ∃ p, !impDef p h u ∧ ∃ q, !impDef q p d ∧ ∃ r, !impDef r d h ∧
    ∃ s, !impDef s a h ∧ ∃ t, !impDef t r s ∧ !impDef y q t”

def cAxiomDef : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “n. ∃ a, ∃ d, ∃ h, ∃ u, n = 0 ∨ !head6Def n d a h ∨ !head5Def n d h ∨
    !head4Def n h d a ∨ !head3Def n h d a ∨ !head2Def n d a h ∨ !head1Def n d h ∨
    (u ≤ d ∧ !rho8Def n d a h u) ∨ (a ≠ d ∧ a ≠ h ∧ !bundleDef n h d a)”
def cRuleDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “r xs. !cAxiomDef r ∨ (∃ b, !memberFormula b xs ∧ ∃ c, !impDef c b r ∧ !memberFormula c xs) ∨
    (∃ i, ∃ b, !memberFormula b xs ∧ !allDef r i b)”
/-- Some `cRule`-trace contains `x`. -/
def D : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ p, !(traceFormula cRuleDef) p ∧ !memberFormula x p”

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


lemma head1Def_iff (y d h : M) : head1Def.val.Evalb ![y, d, h] ↔ y = (codes (V := M)).head1 d h := by
  simp [head1Def, OpenTuring.Calculus.SevenHead.Generic.Codes.head1, OpenTuring.Calculus.SevenHead.Generic.Codes.ex,
    OpenTuring.Calculus.SevenHead.Generic.Codes.neg, codes, cex, cneg]
lemma head2Def_iff (y d a h : M) : head2Def.val.Evalb ![y, d, a, h] ↔ y = (codes (V := M)).head2 d a h := by
  simp [head2Def, OpenTuring.Calculus.SevenHead.Generic.Codes.head2, codes]
lemma head3Def_iff (y h d a : M) : head3Def.val.Evalb ![y, h, d, a] ↔ y = (codes (V := M)).head3 h d a := by
  simp [head3Def, OpenTuring.Calculus.SevenHead.Generic.Codes.head3, codes]
lemma head4Def_iff (y h d a : M) : head4Def.val.Evalb ![y, h, d, a] ↔ y = (codes (V := M)).head4 h d a := by
  simp [head4Def, OpenTuring.Calculus.SevenHead.Generic.Codes.head4, codes]
lemma head5Def_iff (y d h : M) : head5Def.val.Evalb ![y, d, h] ↔ y = (codes (V := M)).head5 d h := by
  simp [head5Def, OpenTuring.Calculus.SevenHead.Generic.Codes.head5, OpenTuring.Calculus.SevenHead.Generic.Codes.ex,
    OpenTuring.Calculus.SevenHead.Generic.Codes.neg, codes, cex, cneg]
lemma head6Def_iff (y d a h : M) : head6Def.val.Evalb ![y, d, a, h] ↔ y = (codes (V := M)).head6 d a h := by
  simp [head6Def, OpenTuring.Calculus.SevenHead.Generic.Codes.head6, codes]
private lemma matrixOnMembersDef_iff (y a d : M) :
    matrixOnMembersDef.val.Evalb ![y, a, d] ↔ y = (codes (V := M)).matrixOnMembers a d := by
  simp [matrixOnMembersDef, OpenTuring.Calculus.SevenHead.Generic.Codes.matrixOnMembers, codes]

lemma witnessesCoveredDef_iff (y a d : M) :
    witnessesCoveredDef.val.Evalb ![y, a, d] ↔ y = (codes (V := M)).witnessesCovered a d := by
  simp [witnessesCoveredDef, matrixOnMembersDef_iff, OpenTuring.Calculus.SevenHead.Generic.Codes.witnessesCovered, codes]

private lemma hullClosedDef_iff (y a d h : M) :
    hullClosedDef.val.Evalb ![y, a, d, h] ↔ y = (codes (V := M)).hullClosed a d h := by
  simp [hullClosedDef, witnessesCoveredDef_iff, OpenTuring.Calculus.SevenHead.Generic.Codes.hullClosed,
    OpenTuring.Calculus.SevenHead.Generic.Codes.neg, codes, cneg]

private lemma quantifiedGateDef_iff (y a d h : M) :
    quantifiedGateDef.val.Evalb ![y, a, d, h] ↔ y = (codes (V := M)).qGate h d a := by
  simp [quantifiedGateDef, witnessesCoveredDef_iff, hullClosedDef_iff,
    OpenTuring.Calculus.SevenHead.Generic.Codes.qGate, OpenTuring.Calculus.SevenHead.Generic.Codes.gateBody, OpenTuring.Calculus.SevenHead.Generic.Codes.neg, codes, cneg]

lemma bundleDef_iff (y a b c : M) : bundleDef.val.Evalb ![y, a, b, c] ↔ y = (codes (V := M)).bundle a b c := by
  simp [bundleDef, quantifiedGateDef_iff, OpenTuring.Calculus.SevenHead.Generic.Codes.bundle, OpenTuring.Calculus.SevenHead.Generic.Codes.neg,
    OpenTuring.Calculus.SevenHead.Generic.Codes.eqVac, OpenTuring.Calculus.SevenHead.Generic.Codes.memVac, codes]

lemma rho8Def_iff (y d a h u : M) :
    rho8Def.val.Evalb ![y, d, a, h, u] ↔ y = (codes (V := M)).rho8 d a h u := by
  simp [rho8Def, OpenTuring.Calculus.SevenHead.Generic.Codes.rho8, codes]

lemma cAxiomDef_defined : 𝚺ᴬ₁.DefinedPred (cAxiom (M := M)) cAxiomDef := .mk (by
  intro v
  simp [cAxiomDef, cAxiom, head1Def_iff, head2Def_iff, head3Def_iff, head4Def_iff,
    head5Def_iff, head6Def_iff, bundleDef_iff]
  simp [Matrix.comp_vecCons', Function.comp_def, Matrix.constant_eq_singleton, rho8Def_iff])


lemma cRuleDef_defined : 𝚺ᴬ₁.DefinedRel (cRule (M := M)) cRuleDef := .mk (by
  intro v
  simp [cRuleDef, cRule, Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons',
    cAxiomDef_defined.iff, memberFormula_defined.iff])

lemma cTrace_defined : 𝚺ᴬ₁.DefinedPred (modelTrace (cRule (M := M))) (traceFormula cRuleDef) :=
  traceFormula_defined cRuleDef cRule cRuleDef_defined

end

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma D_iff (x : M) : D.val.Evalb ![x] ↔ ∃ p, modelTrace cRule p ∧ modelMember x p := by
  simp [D, Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons', cTrace_defined.iff,
    memberFormula_defined.iff]

end

/-- `C` proves `x` (in `ℕ`). -/
def CProv (x : ℕ) : Prop := D.val.Evalb ![x]

end OpenTuring.Halting
