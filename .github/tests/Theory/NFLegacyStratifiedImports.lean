module
import OpenTuring.Logic.StratifiedDefinitions.FunctionSubstitution
import OpenTuring.SetTheory.Membership.InterpretedGraphs
import OpenTuring.SetTheory.Membership.StratifiedFormulas.Graphs
import OpenTuring.SetTheory.Graphs.PowersetLifting

/-! Check declarations at their canonical stratified-formula and graph imports. -/
set_option warningAsError true
open OpenTuring.Theory.NF

#check Definable.substitute
#check Definable.graphAt_left_parameter
#check Definable.interpretedAt
#check HomogeneousGraphs.identity_bijection
#check SingletonGraphs.singletons_reflect_equinumerous
#check PowerGraphs.singletons_powerset_exchange
