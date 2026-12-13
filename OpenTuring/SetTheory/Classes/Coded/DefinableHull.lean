module
public import OpenTuring.SetTheory.Classes.Coded.StageEnumeration

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion


open OpenTuring.SetTheory.Coding.FormulaWords (satisfiesDef arityDef formulaWordDef tupleUniverseDef)

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (a b : V) => a ∈ b)

@[expose] def QueryDetermines (S word i args x : V) : Prop :=
  ∀ y ∈ S, Satisfies S word i (args ⁀' y) ↔ y = x

def queryDeterminesDef : SetTheorySemisentence 5 :=
  “S word i args x. ∀ y ∈ S,
    (∃ extended, !seqCons.dfn extended args y ∧ !satisfiesDef S word i extended) ↔ y = x”

theorem queryDetermines_defines :
    Defined (fun v : Fin 5 → V => QueryDetermines (v 0) (v 1) (v 2) (v 3) (v 4)) queryDeterminesDef :=
  .mk fun v => by simp [queryDeterminesDef, QueryDetermines, seqCons.defined.iff, satisfies_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- A point is singled out over a set structure using a tuple of
parameters from the indicated parameter set. -/
@[expose] def UniquelyDefinedFrom (D S x : V) : Prop :=
  ∃ word, IsFormulaWord word ∧ ∃ i ∈ lh word, ∃ args ∈ tupleUniverse D,
    nodeArity word i = SetTheory.succ (lh args) ∧ QueryDetermines S word i args x

def uniquelyDefinedFromDef : SetTheorySemisentence 3 :=
  “D S x. ∃ word len, !formulaWordDef word ∧ !lh.dfn len word ∧ ∃ i ∈ len, ∃ args size arity,
    !tupleUniverseDef D args ∧ !lh.dfn size args ∧ !succ.dfn arity size ∧ !arityDef arity word i ∧
    !queryDeterminesDef S word i args x”

theorem uniquelyDefinedFrom_defines : ℒₛₑₜ-relation₃[V] UniquelyDefinedFrom via uniquelyDefinedFromDef :=
  .mk fun v => by simp [uniquelyDefinedFromDef, UniquelyDefinedFrom, formulaWord_defines.iff,
    lh.defined.iff, tupleUniverse_defines.iff, succ.defined.iff, arity_defines.iff,
    queryDetermines_defines.iff, eq_comm, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- Definable closure in the set structure, using the model's own
formula words and parameter tuples. -/
noncomputable def definableHull (D S : V) : V :=
  sep S (UniquelyDefinedFrom D S) (by
    letI := (uniquelyDefinedFrom_defines (V := V)).to_definable
    exact DefinableRel₃.comp (P := UniquelyDefinedFrom) (DefinableFunction.const D)
      (DefinableFunction.const S) (DefinableFunction.projection 0))

theorem mem_definableHull {D S x : V} : x ∈ definableHull D S ↔ x ∈ S ∧ UniquelyDefinedFrom D S x :=
  mem_sep_iff

def definableHullDef : SetTheorySemisentence 3 := “H D S. ∀ x, x ∈ H ↔ x ∈ S ∧ !uniquelyDefinedFromDef D S x”

theorem definableHull_defines : ℒₛₑₜ-function₂[V] definableHull via definableHullDef :=
  .mk fun v => by simp [definableHullDef, uniquelyDefinedFrom_defines.iff, mem_ext_iff, mem_definableHull,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- A finite first-order formula that uniquely defines a point over a
stage gives a query for the model's internally coded hull. -/
theorem mem_definableHull_of_formula {D S x : V} {n : Nat} (included : D ⊆ S) (inside : x ∈ S)
    (φ : OpenTuring.FirstOrder.MembershipFragment.Formula (n + 1)) (params : Fin n → Domain E D)
    (defines : ∀ y (hy : y ∈ S), φ.eval (domainMem S) (Fin.cases (⟨y,hy⟩ : Domain E S)
      (fun i => ⟨(params i).val, included _ (params i).property⟩)) ↔ y = x) : x ∈ definableHull D S := by
  have empty : IsFormulaWord (∅ : V) := by simp [IsFormulaWord]
  obtain ⟨word, i, encoded⟩ := encode_finite_formula φ ∅ empty
  obtain ⟨args, matchD⟩ := matching_arguments_exist params
  let vS : Fin n → Domain E S := fun j => ⟨(params j).val, included _ (params j).property⟩
  have matchS : MatchesArguments args vS :=
    ⟨⟨matchD.tuple.1, matchD.tuple.2.1, subset_trans matchD.tuple.2.2 included⟩, matchD.reads⟩
  have paramArgs : args ∈ tupleUniverse D :=
    (mem_tupleUniverse _ _).mpr ⟨matchD.tuple.1, matchD.tuple.2.1.symm ▸ ofNat_mem_ω n, matchD.tuple.2.2⟩
  have arity : nodeArity word i = SetTheory.succ (lh args) :=
    encoded.arity.trans ((num_succ_def n).trans (congrArg SetTheory.succ matchD.tuple.2.1.symm))
  refine mem_definableHull.mpr ⟨inside, word, encoded.formed, i, encoded.indexMem, args, paramArgs, arity, ?_⟩
  intro y hy
  have determines := encoded.evaluates (matchS.append (⟨y, hy⟩ : Domain E S))
  exact determines.trans (defines y hy)

theorem subset_definableHull {D S : V} (included : D ⊆ S) : D ⊆ definableHull D S := by
  intro x hx
  have inside : x ∈ S := included x hx
  refine mem_definableHull_of_formula included inside (.eq 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula (1 + 1))
    (fun _ => ⟨x,hx⟩) fun y hy => ?_
  have equality : (⟨y, hy⟩ : Domain E S) = ⟨x, inside⟩ ↔ y = x := Subtype.ext_iff
  have second : (1 : Fin (1 + 1)) = (0 : Fin 1).succ := rfl
  simpa only [OpenTuring.FirstOrder.MembershipFragment.Formula.eval, second, Fin.cases_zero, Fin.cases_succ] using equality

end OpenTuring.SetTheory.RelativeHierarchy
