module
public import OpenTuring.SetTheory.Order.DefinableOrder

/-! Patterns of a represented binary class along the model's own ordinals.
Every predicate below has a formula in the existing relational language;
all set and ordinal quantifiers range over the given square context. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

def TracePattern (b : A) (domain pattern index : V) : Prop :=
  ∀x, N.mem x pattern ↔ N.mem x domain ∧ N.square.rel b x index

def RecurrentPattern (b : A) (domain pattern : V) : Prop :=
  ∀bound, Ordinal N.mem bound → ∃index, Ordinal N.mem index ∧ N.mem bound index ∧
    N.TracePattern b domain pattern index

def PatternStops (b : A) (domain pattern bound : V) : Prop :=
  Ordinal N.mem bound ∧ ∀index, Ordinal N.mem index → N.mem bound index →
    ¬N.TracePattern b domain pattern index

def LeastPatternStop (b : A) (domain pattern bound : V) : Prop :=
  N.PatternStops b domain pattern bound ∧ ∀earlier, N.mem earlier bound →
    ¬N.PatternStops b domain pattern earlier

def PatternBound (b : A) (domain bound : V) : Prop :=
  Ordinal N.mem bound ∧ ∀pattern index, Ordinal N.mem index → N.mem bound index →
    N.TracePattern b domain pattern index → N.RecurrentPattern b domain pattern

def LeastPatternBound (b : A) (domain bound : V) : Prop :=
  N.PatternBound b domain bound ∧ ∀earlier, N.mem earlier bound → ¬N.PatternBound b domain earlier

theorem tracePattern_def (b : A) : Definable.Relation3 N (N.TracePattern b) := by
  intro n j p k hj hp hk
  exact Definable.all ((Definable.mem (N := N) (n := n+1) (i := 0) (j := p+1) (by omega) (by omega)).iff
    ((Definable.mem (N := N) (n := n+1) (i := 0) (j := j+1) (by omega) (by omega)).and
      (Definable.atom (S := N.square) b (n := n+1) (i := 0) (j := k+1) (by omega) (by omega))))

theorem recurrentPattern_def (b : A) {n j p : Nat} (hj : j < n) (hp : p < n) :
    N.square.Definable n (fun args => N.RecurrentPattern b (args j) (args p)) := by
  have body := (Definable.ordinal (N := N) (n := n+2) (i := 0) (by omega)).and
    ((Definable.mem (N := N) (n := n+2) (i := 1) (j := 0) (by omega) (by omega)).and
      (N.tracePattern_def b (n := n+2) (i := j+2) (j := p+2) (k := 0) (by omega) (by omega) (by omega)))
  exact Definable.all ((Definable.ordinal (N := N) (n := n+1) (i := 0) (by omega)).implies
    (Definable.ex body))

theorem patternStops_def (b : A) : Definable.Relation3 N (N.PatternStops b) := by
  intro n j p k hj hp hk
  have body := (Definable.ordinal (N := N) (n := n+1) (i := 0) (by omega)).implies
    ((Definable.mem (N := N) (n := n+1) (i := k+1) (j := 0) (by omega) (by omega)).implies
      (N.tracePattern_def b (n := n+1) (i := j+1) (j := p+1) (k := 0)
        (by omega) (by omega) (by omega)).not)
  exact (Definable.ordinal (N := N) hk).and (Definable.all body)

theorem leastPatternStop_def (b : A) : Definable.Relation3 N (N.LeastPatternStop b) := by
  intro n j p k hj hp hk
  exact (N.patternStops_def b hj hp hk).and
    (Definable.boundedAll (S := N.square) hk _
      (N.patternStops_def b (n := n+1) (i := j+1) (j := p+1) (k := 0)
        (by omega) (by omega) (by omega)).not)

theorem patternBound_def (b : A) {n j k : Nat} (hj : j < n) (hk : k < n) :
    N.square.Definable n (fun args => N.PatternBound b (args j) (args k)) := by
  have body := (Definable.ordinal (N := N) (n := n+2) (i := 0) (by omega)).implies
    ((Definable.mem (N := N) (n := n+2) (i := k+2) (j := 0) (by omega) (by omega)).implies
      ((N.tracePattern_def b (n := n+2) (i := j+2) (j := 1) (k := 0)
        (by omega) (by omega) (by omega)).implies
        (N.recurrentPattern_def b (n := n+2) (j := j+2) (p := 1) (by omega) (by omega))))
  exact (Definable.ordinal (N := N) hk).and (Definable.all (Definable.all body))

theorem leastPatternBound_def (b : A) {n j k : Nat} (hj : j < n) (hk : k < n) :
    N.square.Definable n (fun args => N.LeastPatternBound b (args j) (args k)) :=
  (N.patternBound_def b hj hk).and (Definable.boundedAll (S := N.square) hk _
    (N.patternBound_def b (n := n+1) (j := j+1) (k := 0) (by omega) (by omega)).not)

end OpenTuring.SquareRepresentation.SquareContext
