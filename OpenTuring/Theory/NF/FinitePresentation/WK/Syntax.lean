module
public import OpenTuring.Theory.NF.FinitePresentation.Foundation.Theory
public import OpenTuring.Theory.NF.FiniteAxioms.CoreModels
public import OpenTuring.FirstOrder.FormulaInterpretation.Semantics

/-! The literal relational inclusion from the membership language to WK.
No operation is interpreted as logical equality. The semantic reading uses
the already constructed equality quotient of the twenty-two core clauses. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation.WK
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder

def relation : {k : Nat} → Language.Set.Rel k → FiniteAxioms.RelationSymbol k
  | _,.eq => .equal
  | _,.mem => .member

def interpretation : FormulaInterpretation ℒₛₑₜ FiniteAxioms.language where
  terms.function f := nomatch f
  relation r := .rel (relation r) (fun i => .bvar i)

abbrev translate {ξ : Type u} {n : Nat} (p : Semiformula ℒₛₑₜ ξ n) := interpretation.translate p

@[instance_reducible] def quotientMembership {A : Type u} {s : FiniteAxioms.Signature A}
    (core : FiniteAxioms.CoreLaws s) : SetStructure core.Space :=
  ⟨fun y x => core.membership x y⟩

def quotientReading {A : Type u} {s : FiniteAxioms.Signature A}
    (core : FiniteAxioms.CoreLaws s) :
    letI := quotientMembership core
    interpretation.Semantics (standardStructure core.Space) (FiniteAxioms.structureOf s) := by
  let := quotientMembership core
  refine ⟨core.inj,core.representative,?_,?_⟩
  · intro k f
    exact nomatch f
  · intro k r values
    cases r with
    | eq =>
      change s.equal (values 0) (values 1) ↔ core.inj (values 0) = core.inj (values 1)
      exact core.inj_eq.symm
    | mem => rfl

theorem translate_eval {A : Type u} {s : FiniteAxioms.Signature A}
    (core : FiniteAxioms.CoreLaws s) (p : SetTheorySentence) :
    letI := quotientMembership core
    letI : Nonempty core.Space := core.nfModel.nonempty
    @Semiformula.Evalb FiniteAxioms.language A 0 (FiniteAxioms.structureOf s) ![] (translate p) ↔
      core.Space↓[ℒₛₑₜ] ⊧ p := by
  let := quotientMembership core
  let : Nonempty core.Space := core.nfModel.nonempty
  have emptyBound : (quotientReading core).map ∘ (![] : Fin 0 → A) = ![] :=
    funext (fun i => Fin.elim0 i)
  have emptyFree : (quotientReading core).map ∘ (Empty.elim : Empty → A) = Empty.elim :=
    funext (fun i => Empty.elim i)
  simpa only [models_iff,Semiformula.Realize,Semiformula.Evalb,emptyBound,emptyFree] using
    (quotientReading core).formula_value p ![] Empty.elim

end OpenTuring.Theory.NF.FinitePresentation.WK
