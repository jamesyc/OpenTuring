module
import OpenTuring.Encoding.Words

set_option warningAsError true in
assert_not_imported OpenTuring.Encoding.Pairing.Cantor OpenTuring.Encoding.Words.Cantor
  OpenTuring.Rewriting OpenTuring.Search.Scheduler OpenTuring.Calculus.RelationEquations
