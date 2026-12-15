module
import NF130.Calculus
meta import NF130.Calculus

/-! The controller generator and the six logical rules must see the same
postfix words, in the same order. This is not a simulation theorem. -/
open NF130.Calculus

#guard String.join (rowOrder.map fun r => word r ++ "\n") == (include_str "../../data/rows.txt")
