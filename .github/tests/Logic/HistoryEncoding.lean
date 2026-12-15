module
import OpenTuring.Logic.GroupedBinaryStep
import OpenTuring.SetTheory.BinaryHalting

open OpenTuring.Machine.Binary OpenTuring.Logic.Membership OpenTuring.SetTheory.Standard

variable {Q : Type} (labels : StateEncoding Q) (table : Transition Q)

example {V : Type} (E : V → V → Prop) (env : Nat → V) (q : Q) :
    eval E (binaryHaltingSentenceWith (HistoryEdge.grouped labels table) labels table q).formula env ↔
      eval E (binaryHaltingSentence labels table q).formula env :=
  binaryHaltingSentenceWith_congr (HistoryEdge.reads_grouped labels table)
    (HistoryEdge.reads_flat labels table) q env

-- Compare the compact grouped route directly to the frozen raw syntax.
example {V : Type u} (E : V → V → Prop) (env : Nat → V) (q : Q) :
    eval E (binaryHaltingSentenceWith (HistoryEdge.grouped labels table) labels table q).formula env ↔
      eval E (UncheckedSetFormula.binaryHalting labels table q) env :=
  binaryHaltingSentenceWith_iff_binaryHalting (HistoryEdge.reads_grouped labels table) q env

example (q : Q) (env : Nat → ZFSet.{0}) :
    eval memSet (binaryHaltingSentenceWith (HistoryEdge.grouped labels table) labels table q).formula env ↔
      ∃ n, OpenTuring.PartialRun.advance (step table) (Zipper.blank q).project n = none :=
  eval_binaryHaltingWith_iff_execute (HistoryEdge.reads_grouped labels table) q env

example (start : Zipper Q) (q : Q) (env : Nat → ZFSet.{0}) :
    eval memSet (binaryObservationSentenceWith (HistoryEdge.grouped labels table) labels start
      (Observation.atState labels q)).formula env ↔
    eval memSet (binaryObservationSentence labels table start (Observation.atState labels q)).formula env :=
  (eval_binaryObservationWith_iff_execute (HistoryEdge.reads_grouped labels table) start
    (Observation.reads_atState labels q) env).trans
    (eval_binaryObservationWith_iff_execute (HistoryEdge.reads_flat labels table) start
      (Observation.reads_atState labels q) env).symm
