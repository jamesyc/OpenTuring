module
import OpenTuring.Theory.I0.Iteration.Consistency

open FFL.Entailment

example : Consistent OpenTuring.Theory.I0.zfcI0 →
    Consistent OpenTuring.SetTheory.Rank.rankChoiceTheory :=
  OpenTuring.Theory.I0.Iteration.rank_choice_consistency_of_i0
