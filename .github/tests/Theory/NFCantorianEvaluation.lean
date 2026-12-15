module
import OTAxiomCheck
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianMixedNumericClauses
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianFlagTransport
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.WindowFrameSupports

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Syntax OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedAlgebra.eval_mem,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.eval_cantorian_at,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.eval_failure,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.flag_atom,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.target_image,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.flag_relation_total,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.flag_relation_onto,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.flag_relation_reflects,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.flag_relation_unique,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.flag_domain_eq,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.mixed_extension,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.c1_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.c2_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.c3_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.transfer_flags,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.mixed_support_of_frames]

open OpenTuring.Theory.NF.FiniteAxioms

example : OperationTag.flag 0 = 23 := rfl
example : OperationTag.flag 1 = 24 := rfl
example : OperationTag.flag 2 = 25 := rfl
example (i : Fin 3) :
    (OperationTag.flag i).val = (Evaluation.CantorianSelectors.flagIndex i).val + 22 :=
  congrArg Fin.val (Evaluation.SupportedWindow.flag_wire i)
