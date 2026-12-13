module
public import Berkeley_279.Source.Syntax
public import OpenTuring.Calculus.CGB2.Emitter
@[expose] public section

namespace Berkeley_279.Source

/- Generated from the supplied emitter-graph.json. Do not edit by hand. -/
def axiom1 : Formula :=
  (.I (.Q 2 (.I (.I (.I (.N 2 0) (.N 2 1)) (.I (.I (.N 2 1) (.N 2 0)) .F)) .F)) (.I (.E 1 0) .F))

def axiom2 : Formula :=
  (.I (.Q 1 (.I (.Q 3 (.I (.I (.N 3 1) .F) (.N 3 0))) (.N 1 0))) (.N 1 0))

def axiom3 : Formula :=
  (.I (.Q 1 (.I (.Q 3 (.I (.I (.I (.I (.I (.N 3 2) .F) (.N 3 0)) (.N 3 1)) (.I (.I (.N 3 1) (.I (.I (.N 3 2) .F) (.N 3 0))) .F)) .F)) .F)) .F)

def axiom4 : Formula :=
  (.I (.Q 1 (.I (.Q 0 (.I (.Q 4 (.I (.Q 1 (.I (.Q 3 (.I (.I (.I (.Q 2 (.I (.I (.N 2 0) .F) (.Q 5 (.I (.I (.Q 7 (.Q 8 (.I (.I (.I (.I (.I (.I (.I (.N 8 0) (.N 2 8)) .F) (.N 7 4)) .F) (.N 8 7)) .F) (.N 5 7)))) .F) (.I (.Q 7 (.Q 8 (.I (.I (.I (.I (.I (.I (.I (.N 8 0) (.N 2 8)) .F) (.N 7 0)) .F) (.N 8 7)) .F) (.N 3 7)))) (.Q 7 (.Q 8 (.I (.I (.I (.I (.I (.I (.I (.N 8 0) (.N 5 8)) .F) (.N 7 0)) .F) (.N 8 7)) .F) (.N 1 7))))))))) (.Q 7 (.Q 8 (.I (.I (.I (.I (.I (.I (.I (.N 8 0) (.N 3 8)) .F) (.N 7 4)) .F) (.N 8 7)) .F) (.N 1 7))))) .F) (.N 3 0))) (.N 1 0))) (.Q 3 (.I (.Q 7 (.Q 8 (.I (.I (.I (.I (.I (.I (.I (.N 8 0) (.N 3 8)) .F) (.N 7 4)) .F) (.N 8 7)) .F) (.N 3 7)))) (.N 3 1))))) .F)) .F)) .F)

def operations : List OpenTuring.Calculus.CGB2.Emitter.Op := [
  .push, .push, .inc, .inc, .imp, .inc, .inc, .push, .inc, .push, .inc, .inc, .imp, .inc,
  .inc, .imp, .push, .inc, .push, .inc, .inc, .imp, .inc, .inc, .push, .push, .inc, .inc,
  .imp, .inc, .inc, .imp, .push, .inc, .inc, .imp, .imp, .push, .inc, .inc, .imp, .push,
  .inc, .inc, .imp, .inc, .push, .push, .inc, .imp, .inc, .inc, .inc, .push, .inc, .inc,
  .imp, .imp, .push, .inc, .push, .inc, .inc, .inc, .imp, .inc, .inc, .push, .inc, .inc,
  .imp, .push, .push, .inc, .inc, .inc, .imp, .inc, .inc, .imp, .push, .inc, .inc, .inc,
  .imp, .inc, .push, .push, .inc, .imp, .inc, .inc, .imp, .push, .inc, .imp, .inc, .push,
  .push, .inc, .imp, .inc, .inc, .imp, .push, .inc, .inc, .push, .inc, .inc, .inc, .imp,
  .inc, .inc, .push, .inc, .inc, .imp, .push, .push, .inc, .inc, .inc, .imp, .inc, .inc,
  .imp, .push, .inc, .push, .inc, .inc, .inc, .imp, .inc, .inc, .imp, .push, .inc, .push,
  .inc, .inc, .inc, .imp, .inc, .inc, .push, .inc, .inc, .push, .inc, .inc, .inc, .imp,
  .inc, .inc, .push, .inc, .inc, .imp, .push, .push, .inc, .inc, .inc, .imp, .inc, .inc,
  .imp, .imp, .push, .inc, .inc, .imp, .imp, .push, .inc, .inc, .imp, .push, .inc, .inc,
  .inc, .imp, .inc, .push, .inc, .inc, .imp, .push, .inc, .imp, .inc, .push, .inc, .inc,
  .imp, .push, .push, .inc, .inc, .imp, .inc, .inc, .push, .inc, .inc, .imp, .push, .push,
  .inc, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .inc, .push, .inc, .inc,
  .inc, .inc, .inc, .inc, .inc, .inc, .push, .inc, .inc, .imp, .inc, .inc, .imp, .push,
  .inc, .inc, .imp, .push, .inc, .inc, .inc, .inc, .push, .inc, .inc, .inc, .inc, .inc,
  .inc, .inc, .imp, .inc, .inc, .imp, .push, .inc, .inc, .imp, .push, .inc, .inc, .inc,
  .inc, .inc, .inc, .inc, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp,
  .inc, .inc, .imp, .push, .inc, .inc, .imp, .push, .inc, .inc, .inc, .inc, .inc, .inc,
  .inc, .push, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .inc, .imp, .push, .inc, .inc,
  .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .push, .inc, .inc, .inc, .inc, .inc,
  .inc, .inc, .imp, .inc, .push, .inc, .inc, .imp, .push, .push, .inc, .inc, .inc, .inc,
  .inc, .inc, .inc, .inc, .imp, .inc, .inc, .push, .inc, .inc, .inc, .inc, .inc, .inc,
  .inc, .inc, .push, .inc, .inc, .imp, .inc, .inc, .imp, .push, .inc, .inc, .imp, .push,
  .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .inc, .imp, .push, .inc,
  .inc, .imp, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .push, .inc, .inc, .inc,
  .inc, .inc, .inc, .inc, .inc, .imp, .inc, .inc, .imp, .push, .inc, .inc, .imp, .push,
  .inc, .inc, .inc, .inc, .inc, .inc, .inc, .push, .inc, .inc, .inc, .imp, .inc, .inc,
  .imp, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .push, .inc,
  .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .push, .push, .inc, .inc, .inc, .inc,
  .inc, .inc, .inc, .inc, .imp, .inc, .inc, .push, .inc, .inc, .inc, .inc, .inc, .inc,
  .inc, .inc, .push, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .inc, .imp, .push, .inc,
  .inc, .imp, .push, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .inc,
  .imp, .push, .inc, .inc, .imp, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .push,
  .inc, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .inc, .imp, .push, .inc,
  .inc, .imp, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .push, .inc, .imp, .inc,
  .inc, .imp, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .push,
  .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .imp, .imp, .push, .inc, .inc,
  .inc, .inc, .inc, .imp, .inc, .imp, .push, .inc, .inc, .imp, .inc, .push, .push, .inc,
  .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .inc, .push, .inc, .inc, .inc,
  .inc, .inc, .inc, .inc, .inc, .push, .inc, .inc, .inc, .imp, .inc, .inc, .imp, .push,
  .inc, .inc, .imp, .push, .inc, .inc, .inc, .inc, .push, .inc, .inc, .inc, .inc, .inc,
  .inc, .inc, .imp, .inc, .inc, .imp, .push, .inc, .inc, .imp, .push, .inc, .inc, .inc,
  .inc, .inc, .inc, .inc, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp,
  .inc, .inc, .imp, .push, .inc, .inc, .imp, .push, .inc, .inc, .inc, .inc, .inc, .inc,
  .inc, .push, .inc, .imp, .inc, .inc, .imp, .push, .inc, .inc, .inc, .inc, .inc, .inc,
  .inc, .inc, .imp, .inc, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc,
  .imp, .push, .inc, .inc, .imp, .push, .push, .inc, .inc, .inc, .imp, .inc, .inc, .imp,
  .push, .inc, .inc, .inc, .imp, .inc, .push, .push, .inc, .imp, .inc, .inc, .imp, .push,
  .inc, .imp, .inc, .push, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp,
  .inc, .inc, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .push, .inc, .inc,
  .inc, .imp, .inc, .inc, .imp, .push, .inc, .inc, .imp, .push, .inc, .inc, .inc, .inc,
  .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .inc, .imp, .push, .inc,
  .inc, .imp, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .push, .inc, .inc, .inc,
  .inc, .inc, .inc, .inc, .inc, .imp, .inc, .inc, .imp, .push, .inc, .inc, .imp, .push,
  .inc, .inc, .inc, .inc, .inc, .inc, .inc, .push, .inc, .inc, .inc, .imp, .inc, .inc,
  .imp, .push, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .push, .inc,
  .inc, .inc, .inc, .inc, .inc, .inc, .imp, .inc, .push, .inc, .push, .inc, .inc, .inc,
  .imp, .inc, .inc, .imp, .push, .inc, .inc, .inc, .imp, .inc, .imp, .push, .inc, .inc,
  .inc, .inc, .imp, .inc, .push, .inc, .inc, .imp, .push, .imp, .inc, .push, .inc, .inc,
  .imp, .push, .inc, .imp, .inc, .push, .inc, .inc, .imp
]

end Berkeley_279.Source
