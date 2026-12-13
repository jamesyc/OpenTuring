module
import OpenTuring.Theory.I3.Sentence

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.I3.Extension OpenTuring.Theory.I3.NamedModels OpenTuring.Theory.I3.Model
  OpenTuring.Theory.ZF.Axioms OpenTuring.SetTheory.Square.FromClassModel

example : Closed OpenTuring.Theory.I3.i3Axiom := OpenTuring.Theory.I3.i3_closed
