module
import OTAxiomCheck
import OpenTuring.Search.CommandPlans.Framing

run_cmd OTAxiomCheck.check .exact [`propext, `Quot.sound] [
  `OpenTuring.Search.ProofCommands.plan_hit_append,
  `OpenTuring.Search.ProofCommands.plan_exhausts]
