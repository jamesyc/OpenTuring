module
import OTAxiomCheck
import OpenTuring.Theory.NF.ArithmeticSoundness

run_cmd OTAxiomCheck.check .exact [`propext, `Quot.sound] [
  `OpenTuring.Logic.Membership.ArithmeticTranslation.Reads.formula]
run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.arithmeticSentence_eval,
  `OpenTuring.Theory.NF.SetModel.canonicalNaturals_paModel,
  `OpenTuring.Theory.NF.SigmaOneSound.consistent,
  `OpenTuring.Theory.NF.SigmaOneSound.not_derives_of_false,
  `OpenTuring.Theory.NF.SigmaOneSound.consistent_adjoin_neg_of_false]
