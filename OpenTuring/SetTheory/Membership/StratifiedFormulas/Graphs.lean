module
public import OpenTuring.Logic.StratifiedDefinitions
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Types

/-! Stratified membership formulas for ambient pairs and homogeneous graph
lookup. Type offsets concern the ambient membership relation, not a
particular set model. -/
@[expose] public section

namespace OpenTuring.Theory.NF.Definable
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Arithmetic
variable {V : Type u} {E : V → V → Prop} {n : Nat}
variable {types : Fin n → Int}

theorem pair [Nonempty V] (i j p : Fin n)
    (same : types i = types j) (result : types p = types i + 1) :
    Definable E types (fun args => OpenTuring.SetTheory.Arithmetic.Pair E (args i) (args j) (args p)) := by
  refine ⟨(ScopedFormula.pair i j p).formula,
    fun _ => Classical.choice ‹Nonempty V›, fun _ => 0, ?_, ?_⟩
  · apply stratifiedAt_pair <;> simpa only [withParameters_input]
  · intro args
    simp only [ScopedFormula.eval_formula_pair, withParameters_input]

theorem orderedPair [Nonempty V] (i j p : Fin n)
    (same : types i = types j) (result : types p = types i + 2) :
    Definable E types (fun args => OpenTuring.SetTheory.Arithmetic.OrderedPair E (args i) (args j) (args p)) := by
  refine ⟨(ScopedFormula.orderedPair i j p).formula,
    fun _ => Classical.choice ‹Nonempty V›, fun _ => 0, ?_, ?_⟩
  · apply stratifiedAt_orderedPair <;> simpa only [withParameters_input]
  · intro args
    simp only [ScopedFormula.eval_formula_orderedPair, withParameters_input]

theorem graphAt [Nonempty V] (graph i j : Fin n)
    (same : types i = types j) (result : types graph = types i + 3) :
    Definable E types (fun args => OpenTuring.SetTheory.Arithmetic.At E (args graph) (args i) (args j)) := by
  refine ⟨(ScopedFormula.graphAt graph i j).formula,
    fun _ => Classical.choice ‹Nonempty V›, fun _ => 0, ?_, ?_⟩
  · apply stratifiedAt_graphAt <;> simpa only [withParameters_input]
  · intro args
    simp only [ScopedFormula.eval_formula_graphAt, withParameters_input]

/-- Looking up an internal graph parameter keeps the two argument types equal. -/
theorem graph_parameter [Nonempty V] (i j : Fin n) (same : types i = types j) (graph : V) :
    Definable E types (fun args => OpenTuring.SetTheory.Arithmetic.At E graph (args i) (args j)) := by
  have h : Definable E (Fin.cases (types i + 3) types)
      (fun args => OpenTuring.SetTheory.Arithmetic.At E (args 0) (args i.succ) (args j.succ)) :=
    graphAt 0 i.succ j.succ (by simpa using same) (by simp)
  simpa only [Fin.cases_zero, Fin.cases_succ] using h.instantiate (types i + 3) graph

theorem graphAt_left_parameter {n : Nat} {types : Fin n → Int} [Nonempty V]
    (graph y : Fin n) (next : types graph = types y + 3) (x : V) :
    Definable E types (fun args => At E (args graph) x (args y)) := by
  have h : Definable E (Fin.cases (types y) types)
      (fun args => At E (args graph.succ) (args 0) (args y.succ)) :=
    graphAt graph.succ 0 y.succ rfl (by simpa using next)
  exact (h.instantiate (types y) x).congr (fun _ => Iff.rfl)

end OpenTuring.Theory.NF.Definable
