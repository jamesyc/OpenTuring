module
import OpenTuring.Arithmetic.SigmaTranslation
import OpenTuring.Logic.Completeness
import OpenTuring.Logic.TapeFormulas

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.I3.NamedModels OpenTuring.Calculus.RelationEquations
  OpenTuring.Calculus.RelationEquations.Guarded.Signature
