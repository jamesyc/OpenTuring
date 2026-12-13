module
import OpenTuring.Arithmetic.Interpretation.CodeFunction
import OpenTuring.Arithmetic.Interpretation.Marker


set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.ZF.Independence.Theory.Definitions
  OpenTuring.Calculus.SevenHead.Internal.Tait.Instance OpenTuring.Calculus.CGB2.Certificates.Theory

open FFL FFL.FirstOrder OpenTuring.Arithmetic.Interpretation
noncomputable example {L : Language} [L.Encodable] [L.LORDefinable] (ι : Interp L) :
    OpenTuring.Arithmetic.CodeFunction := codeFunction ι

example {L : Language} (ι : Interp L) : Sentence L := markerSentence ι
