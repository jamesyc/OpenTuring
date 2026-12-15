module
public import OpenTuring.Theory.NF.FiniteAxioms.LocalTerms

/-! Numeric atom evaluation for the finite relational signature. Equality and
membership use the odd and even polynomial tags respectively. This operation
evaluates terms; it does not identify syntax quotation codes with term numbers.
-/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.LocalAtoms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

local instance (arity : Nat) : GödelQuote (RelationSymbol arity) V :=
  Bootstrapping.gödelQuoteRel (L := language) arity

theorem isRel_iff (arity symbol : V) :
    language.IsRel arity symbol ↔ arity = 2 ∧ (symbol = 0 ∨ symbol = 1) := by
  change V ⊧/![arity,symbol] relationRecognition.formula.val ↔ _
  simp [relationRecognition,lt_two_iff_le_one,le_one_iff_eq_zero_or_one]

@[simp] theorem quote_equal : (⌜(RelationSymbol.equal : language.Rel 2)⌝ : V) = 0 := rfl

@[simp] theorem quote_member : (⌜(RelationSymbol.member : language.Rel 2)⌝ : V) = 1 := by
  rw [Bootstrapping.quote_rel_def (L := language)]
  change ((1 : Nat) : V) = 1
  simp

theorem formed_arguments {arity symbol arguments : V}
    (relation : language.IsRel arity symbol) (formed : IsUTermVec language arity arguments) :
    arity = 2 ∧ (symbol = 0 ∨ symbol = 1) ∧
      IsUTerm language arguments.[0] ∧ IsUTerm language arguments.[1] := by
  obtain ⟨rfl,symbols⟩ := (isRel_iff _ _).mp relation
  exact ⟨rfl,symbols,formed.nth (by simp),formed.nth (by simp)⟩

theorem scoped_arguments {arity scope symbol arguments : V}
    (relation : language.IsRel arity symbol) (formed : IsSemitermVec language arity scope arguments) :
    arity = 2 ∧ (symbol = 0 ∨ symbol = 1) ∧
      IsSemiterm language scope arguments.[0] ∧ IsSemiterm language scope arguments.[1] := by
  obtain ⟨rfl,symbols⟩ := (isRel_iff _ _).mp relation
  exact ⟨rfl,symbols,formed.nth (by simp),formed.nth (by simp)⟩

noncomputable def atom (bounds symbol arguments : V) : V := by
  classical
  let paired := Numerical.pairValue
    (LocalTerms.term bounds arguments.[0]) (LocalTerms.term bounds arguments.[1])
  exact if symbol = 0 then 2*paired+1 else 2*paired

def atomGraphFrom (lookup : 𝚺ᴬ₁.Semisentence 3) (evaluate : 𝚺ᴬ₁.Semisentence 3) :
    𝚺ᴬ₁.Semisentence 4 :=
  .mkSigma “result bounds symbol args.
    ∃ left right x y, !lookup left args 0 ∧ !lookup right args 1 ∧
      !evaluate x bounds left ∧ !evaluate y bounds right ∧
      ((symbol = 0 ∧ result = 2*((x+y)*(x+y)+x)+1) ∨
       (symbol ≠ 0 ∧ result = 2*((x+y)*(x+y)+x)))”

private theorem atom_defined_from (lookupGraph evaluateGraph : 𝚺ᴬ₁.Semisentence 3)
    (lookup evaluate : V → V → V)
    (lookup_defined : 𝚺ᴬ₁-Function₂ lookup via lookupGraph)
    (evaluate_defined : 𝚺ᴬ₁-Function₂ evaluate via evaluateGraph) :
    𝚺ᴬ₁-Function₃ (fun bounds symbol arguments : V =>
      if symbol = 0 then
        2*Numerical.pairValue (evaluate bounds (lookup arguments 0))
          (evaluate bounds (lookup arguments 1))+1
      else 2*Numerical.pairValue (evaluate bounds (lookup arguments 0))
          (evaluate bounds (lookup arguments 1)))
      via atomGraphFrom lookupGraph evaluateGraph := by
  classical
  refine .mk fun v => ?_
  simp [atomGraphFrom,lookup_defined.iff,evaluate_defined.iff,Numerical.pairValue]
  split_ifs <;> simp_all

noncomputable def atomGraph : 𝚺ᴬ₁.Semisentence 4 := atomGraphFrom nthDef LocalTerms.termGraph

instance atom_defined : 𝚺ᴬ₁-Function₃ (atom : V → V → V → V) via atomGraph :=
  atom_defined_from nthDef LocalTerms.termGraph nth LocalTerms.term nth_defined LocalTerms.term_defined

instance atom_definable : 𝚺ᴬ₁-Function₃ (atom : V → V → V → V) := atom_defined.to_definable

instance atom_definable' (Γ n) : Γᴬ_[n+1]-Function₃ (atom : V → V → V → V) :=
  atom_definable.of_sigmaOne

theorem atom_shift (bounds : V) {arity symbol arguments : V}
    (relation : language.IsRel arity symbol) (formed : IsUTermVec language arity arguments) :
    atom bounds symbol (termShiftVec language arity arguments) = atom bounds symbol arguments := by
  obtain ⟨rfl,_⟩ := (isRel_iff _ _).mp relation
  simp only [atom,nth_termShiftVec formed (by simp : (0 : V) < 2),
    nth_termShiftVec formed (by simp : (1 : V) < 2),
    LocalTerms.term_shift bounds (formed.nth (by simp : (0 : V) < 2)),
    LocalTerms.term_shift bounds (formed.nth (by simp : (1 : V) < 2))]

theorem atom_bShift (head bounds : V) {arity symbol arguments : V}
    (relation : language.IsRel arity symbol) (formed : IsUTermVec language arity arguments) :
    atom (head ∷ bounds) symbol (termBShiftVec language arity arguments) =
      atom bounds symbol arguments := by
  obtain ⟨rfl,_⟩ := (isRel_iff _ _).mp relation
  simp only [atom,nth_termBShiftVec formed (by simp : (0 : V) < 2),
    nth_termBShiftVec formed (by simp : (1 : V) < 2),
    LocalTerms.term_bShift head bounds (formed.nth (by simp : (0 : V) < 2)),
    LocalTerms.term_bShift head bounds (formed.nth (by simp : (1 : V) < 2))]

theorem atom_subst (bounds : V) {arity symbol arguments scope target replacement : V}
    (relation : language.IsRel arity symbol)
    (formed : IsSemitermVec language arity scope arguments)
    (substitution : IsSemitermVec language scope target replacement) :
    atom bounds symbol (termSubstVec language arity replacement arguments) =
      atom (LocalTerms.terms scope bounds replacement) symbol arguments := by
  obtain ⟨rfl,_⟩ := (isRel_iff _ _).mp relation
  simp only [atom,nth_termSubstVec formed.isUTerm (by simp : (0 : V) < 2),
    nth_termSubstVec formed.isUTerm (by simp : (1 : V) < 2),
    LocalTerms.term_subst bounds (formed.nth (by simp : (0 : V) < 2)) substitution,
    LocalTerms.term_subst bounds (formed.nth (by simp : (1 : V) < 2)) substitution]

theorem atom_quote {n k : Nat} (symbol : RelationSymbol k)
    (arguments : Fin k → SyntacticSemiterm language n) (bounds : Fin n → V) :
    atom (matrixToVec bounds) ⌜symbol⌝ (matrixToVec fun i => (⌜arguments i⌝ : V)) =
      (Numerical.atomTerm symbol arguments).val bounds (fun _ => 0) := by
  cases symbol <;>
    simp [atom,Numerical.atomTerm,Numerical.pairTerm_value,LocalTerms.term_quote,
      Matrix.vecHead,Matrix.vecTail,one_add_one_eq_two]

theorem atom_quote_closed {n k : Nat} (symbol : RelationSymbol k)
    (arguments : Fin k → ClosedSemiterm language n) (bounds : Fin n → V) :
    atom (matrixToVec bounds) ⌜symbol⌝ (matrixToVec fun i => (⌜arguments i⌝ : V)) =
      (Numerical.atomTerm symbol arguments).val bounds Empty.elim := by
  cases symbol <;>
    simp [atom,Numerical.atomTerm,Numerical.pairTerm_value,LocalTerms.term_quote_closed,
      Matrix.vecHead,Matrix.vecTail,one_add_one_eq_two]

end OpenTuring.Theory.NF.FiniteAxioms.LocalAtoms
