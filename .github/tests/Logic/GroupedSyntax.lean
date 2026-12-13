module
import OpenTuring.Logic.GroupedBinaryStep.Syntax
import OpenTuring.Logic.BinaryHaltingFormula.Syntax

open OpenTuring.Machine.Binary OpenTuring.Logic.Membership

example {Q : Type v} (labels : StateEncoding Q) (table : Transition Q) (start : Q) : Sentence :=
  binaryHaltingSentenceWith (HistoryEdge.grouped labels table) labels table start
