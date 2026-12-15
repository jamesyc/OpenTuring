module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.HeightBridge

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NFU.Foundation.HeightBridge.proves_height,
  `OpenTuring.Theory.NFU.Foundation.HeightBridge.proves_predicateSplit,
  `OpenTuring.Theory.NFU.Foundation.HeightBridge.sentence_proof]

open FFL FFL.FirstOrder
open OpenTuring.Theory.NFU.Foundation

example {sentence : Sentence language} (member : sentence ∈ HeightBridge.sentences) :
    withInfinityCS ⊢ sentence := HeightBridge.sentence_proof member
