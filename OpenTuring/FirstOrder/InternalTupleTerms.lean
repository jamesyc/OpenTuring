module
public import OpenTuring.FirstOrder.InternalTermIteration
public import OpenTuring.FirstOrder.InternalTermTemplates

/-! Internally coded tuple expressions with a type-raising unary template.
Each input entry consists of a natural-number level and a term code. The
construction is generic in its empty tuple, raising template, binary tuple
template, and the type increment contributed by one tuple layer. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalTupleTerms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {L : Language} [L.Encodable] [L.LORDefinable]

structure Templates where
  empty : Nat
  raise : Nat
  combine : Nat
  increment : Nat

noncomputable def blueprint (L : Language) [L.Encodable] [L.LORDefinable]
    (templates : Templates) : VecRec.Blueprint 0 where
  nil := .mkSigma “y. y = ↑templates.empty”
  adjoin := .mkSigma “y entry tail previous.
    ∃ level, !pi₁Def level entry ∧ ∃ parameter, !pi₂Def parameter entry ∧
    ∃ length, !lenDef length tail ∧
    ∃ raised, !(InternalTermIteration.graph L) raised (level + ↑templates.increment * length) ↑templates.raise parameter ∧
    !(InternalTermTemplates.binaryGraph L) y ↑templates.combine raised previous”

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def construction (L : Language) [L.Encodable] [L.LORDefinable] (templates : Templates) :
    VecRec.Construction V (blueprint L templates) where
  nil _ := (templates.empty : V)
  adjoin _ entry tail previous := InternalTermTemplates.binary L (templates.combine : V)
    (InternalTermIteration.iterate L (π₁ entry+(templates.increment : V)*len tail)
      (templates.raise : V) (π₂ entry)) previous
  nil_defined := .mk fun v => by simp [blueprint,numeral_eq_natCast]
  adjoin_defined := .mk fun v => by
    simp [blueprint,InternalTermIteration.iterate_defined.iff,InternalTermTemplates.binary_defined.iff,
      numeral_eq_natCast]

noncomputable def fold (L : Language) [L.Encodable] [L.LORDefinable]
    (templates : Templates) (entries : V) : V :=
  (construction L templates).result ![] entries

noncomputable def graph (L : Language) [L.Encodable] [L.LORDefinable] (templates : Templates) :
    𝚺ᴬ₁.Semisentence 2 := (blueprint L templates).resultDef

instance fold_defined (templates : Templates) :
    𝚺ᴬ₁-Function₁ (fold L templates : V → V) via graph L templates := .mk fun v => by
  have result := (construction L templates).eval_resultDef v
  have empty : (fun i : Fin 0 => v i.succ.succ) = ![] := funext (fun i => Fin.elim0 i)
  rw [empty] at result
  exact result

instance fold_definable (templates : Templates) : 𝚺ᴬ₁-Function₁ (fold L templates : V → V) :=
  (fold_defined templates).to_definable
instance fold_definable' (templates : Templates) (Γ k) :
    Γᴬ_[k+1]-Function₁ (fold L templates : V → V) := (fold_definable templates).of_sigmaOne

@[simp] theorem fold_nil (templates : Templates) : fold L templates (0 : V) = (templates.empty : V) :=
  (construction L templates).result_nil ![]

@[simp] theorem fold_cons (templates : Templates) (entry tail : V) :
    fold L templates (entry ∷ tail) = InternalTermTemplates.binary L (templates.combine : V)
      (InternalTermIteration.iterate L (π₁ entry+(templates.increment : V)*len tail)
        (templates.raise : V) (π₂ entry)) (fold L templates tail) :=
  (construction L templates).result_adjoin ![] entry tail

def ValidEntries (L : Language) [L.Encodable] [L.LORDefinable] (scope entries : V) : Prop :=
  ∀ i < len entries, IsSemiterm L scope (π₂ entries.[i])

@[simp] theorem validEntries_nil (scope : V) : ValidEntries L scope 0 := by simp [ValidEntries]

theorem validEntries_cons (scope entry tail : V) :
    ValidEntries L scope (entry ∷ tail) ↔ IsSemiterm L scope (π₂ entry) ∧ ValidEntries L scope tail := by
  constructor
  · intro valid
    refine ⟨?_,?_⟩
    · simpa using valid 0 (by simp)
    · intro i within
      simpa using valid (i+1) (by simpa using within)
  · rintro ⟨head,tail_valid⟩ i within
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · simpa using head
    · simpa using tail_valid i (by simpa using within)

theorem fold_isSemiterm (templates : Templates) (scope : V)
    (empty_valid : IsSemiterm L scope (templates.empty : V))
    (raise_valid : IsSemiterm L 1 (templates.raise : V))
    (combine_valid : IsSemiterm L 2 (templates.combine : V))
    (entries : V) (valid : ValidEntries L scope entries) :
    IsSemiterm L scope (fold L templates entries) := by
  induction entries using adjoin_ISigma1.sigma1_succ_induction
  · unfold ValidEntries
    definability
  case nil => simpa only [fold_nil] using empty_valid
  case adjoin entry tail ih =>
    obtain ⟨head,tail_valid⟩ := (validEntries_cons scope entry tail).mp valid
    rw [fold_cons]
    exact InternalTermTemplates.binary_isSemiterm combine_valid
      (InternalTermIteration.isSemiterm raise_valid head _) (ih tail_valid)

namespace ConstantEntries

def blueprint : VecRec.Blueprint 1 where
  nil := .mkSigma “y parameter. y = 0”
  adjoin := .mkSigma “y level tail previous parameter.
    ∃ entry, !pairDef entry level parameter ∧ !adjoinDef y entry previous”

noncomputable def construction : VecRec.Construction V blueprint where
  nil _ := 0
  adjoin parameter level _ previous := ⟪level,parameter 0⟫ ∷ previous
  nil_defined := .mk fun v => by simp [blueprint]
  adjoin_defined := .mk fun v => by simp [blueprint]

end ConstantEntries

noncomputable def constantEntries (levels parameter : V) : V :=
  ConstantEntries.construction.result ![parameter] levels

def constantEntriesGraph : 𝚺ᴬ₁.Semisentence 3 := ConstantEntries.blueprint.resultDef

instance constantEntries_defined : 𝚺ᴬ₁-Function₂ (constantEntries : V → V → V) via constantEntriesGraph :=
  ConstantEntries.construction.result_defined

instance constantEntries_definable : 𝚺ᴬ₁-Function₂ (constantEntries : V → V → V) :=
  constantEntries_defined.to_definable
instance constantEntries_definable' (Γ k) : Γᴬ_[k+1]-Function₂ (constantEntries : V → V → V) :=
  constantEntries_definable.of_sigmaOne

@[simp] theorem constantEntries_nil (parameter : V) : constantEntries 0 parameter = 0 := by
  simp [constantEntries,ConstantEntries.construction]

@[simp] theorem constantEntries_cons (level tail parameter : V) :
    constantEntries (level ∷ tail) parameter = ⟪level,parameter⟫ ∷ constantEntries tail parameter := by
  simp [constantEntries,ConstantEntries.construction]

@[simp] theorem constantEntries_length (levels parameter : V) :
    len (constantEntries levels parameter) = len levels := by
  induction levels using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin level tail ih => simp [ih]

theorem constantEntries_valid (scope levels parameter : V) (valid : IsSemiterm L scope parameter) :
    ValidEntries L scope (constantEntries levels parameter) := by
  induction levels using adjoin_ISigma1.sigma1_succ_induction
  · unfold ValidEntries
    definability
  case nil => simp
  case adjoin level tail ih => simp only [constantEntries_cons,validEntries_cons,pi₂_pair]; exact ⟨valid,ih⟩

noncomputable def constantFold (L : Language) [L.Encodable] [L.LORDefinable]
    (templates : Templates) (parameter : Nat) (levels : V) : V :=
  fold L templates (constantEntries levels (parameter : V))

noncomputable def constantFoldGraph (L : Language) [L.Encodable] [L.LORDefinable]
    (templates : Templates) (parameter : Nat) : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “y levels. ∃ entries, !constantEntriesGraph entries levels ↑parameter ∧
    !(graph L templates) y entries”

instance constantFold_defined (templates : Templates) (parameter : Nat) :
    𝚺ᴬ₁-Function₁ (constantFold L templates parameter : V → V) via constantFoldGraph L templates parameter :=
  .mk fun v => by simp [constantFoldGraph,constantFold,constantEntries_defined.iff,
    (fold_defined templates).iff,numeral_eq_natCast]

instance constantFold_definable (templates : Templates) (parameter : Nat) :
    𝚺ᴬ₁-Function₁ (constantFold L templates parameter : V → V) :=
  (constantFold_defined templates parameter).to_definable
instance constantFold_definable' (templates : Templates) (parameter : Nat) (Γ k) :
    Γᴬ_[k+1]-Function₁ (constantFold L templates parameter : V → V) :=
  (constantFold_definable templates parameter).of_sigmaOne

@[simp] theorem constantFold_nil (templates : Templates) (parameter : Nat) :
    constantFold L templates parameter (0 : V) = (templates.empty : V) := by
  simp only [constantFold,constantEntries_nil,fold_nil]

@[simp] theorem constantFold_cons (templates : Templates) (parameter : Nat) (level tail : V) :
    constantFold L templates parameter (level ∷ tail) = InternalTermTemplates.binary L (templates.combine : V)
      (InternalTermIteration.iterate L (level+(templates.increment : V)*len tail)
        (templates.raise : V) (parameter : V)) (constantFold L templates parameter tail) := by
  simp only [constantFold,constantEntries_cons,fold_cons,constantEntries_length,pi₁_pair,pi₂_pair]

theorem constantFold_isSemiterm (templates : Templates) (scope : V)
    (empty_valid : IsSemiterm L scope (templates.empty : V))
    (raise_valid : IsSemiterm L 1 (templates.raise : V))
    (combine_valid : IsSemiterm L 2 (templates.combine : V))
    (parameter : Nat) (parameter_valid : IsSemiterm L scope (parameter : V)) (levels : V) :
    IsSemiterm L scope (constantFold L templates parameter levels) :=
  fold_isSemiterm templates scope empty_valid raise_valid combine_valid _
    (constantEntries_valid scope levels (parameter : V) parameter_valid)

end OpenTuring.FirstOrder.InternalTupleTerms
