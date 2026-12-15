module
public import OpenTuring.Theory.NF.FiniteAxioms.NumericalSyntax
public import OpenTuring.SetTheory.Omega.Translation

/-! One finite membership-language checker for bounded WK40 satisfaction.
Each matrix has its own fixed support list. The extra c3 support atom is
included through `Numerical.support`. The formula length is independent of
the supplied bound. It asserts no existence of a satisfying valuation. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation
open Numerical

/-- Read the value of one fixed polynomial term as membership in a supplied
set parameter. The first n arguments are numeric; the last two are the
valuation set and the cutoff. The term graph sees only the numeric slots. -/
def numberMember {n : Nat} (term : ArithmeticSemiterm Empty n) (target : Fin (n+2)) :
    SetTheorySemisentence (n+2) :=
  ∃¹ (arithmeticTranslation.domain.operator ![#0] ⋏
    ((Rew.map (Fin.castAdd 2) Empty.elim ▹ arithmeticTranslation.varEqual term) ⋏
      .rel Language.Set.Rel.mem ![#0,#target.succ]))

def trueAtom {n : Nat} (term : ArithmeticSemiterm Empty n) : SetTheorySemisentence (n+2) :=
  numberMember term ⟨n,by omega⟩

def belowAtom {n : Nat} (term : ArithmeticSemiterm Empty n) : SetTheorySemisentence (n+2) :=
  numberMember term ⟨n+1,by omega⟩

/-- Unchecked: quantifier subtrees are replaced by falsum. Use `matrix?`
for arbitrary input; correctness requires an open source formula. -/
def matrix {n : Nat} : Semisentence language n → SetTheorySemisentence (n+2)
  | .rel symbol arguments => trueAtom (atomTerm symbol arguments)
  | .nrel symbol arguments => ∼trueAtom (atomTerm symbol arguments)
  | ⊤ => ⊤
  | ⊥ => ⊥
  | first ⋏ second => matrix first ⋏ matrix second
  | first ⋎ second => matrix first ⋎ matrix second
  | ∀¹ _ | ∃¹ _ => ⊥

abbrev matrix? {n : Nat} (p : Semisentence language n) := readOpen? matrix p

def conjunction {n : Nat} (formulas : List (SetTheorySemisentence n)) : SetTheorySemisentence n :=
  formulas.foldr (· ⋏ ·) ⊤

def numberGuards : SetTheorySemisentence 6 :=
  Matrix.conj fun i : Fin 4 => arithmeticTranslation.domain.operator ![#(i.castAdd 2)]

def clauseDef (clause : Clause) : SetTheorySemisentence 2 :=
  ∀¹^[4] (numberGuards 🡒
    (conjunction ((support clause).map belowAtom) 🡒 matrix (Syntax.body clause)))

def satDef : SetTheorySemisentence 2 := conjunction (clauses.map clauseDef)

end OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction
