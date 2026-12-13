module

public import I3_276.Search.Compile
public import OpenTuring.Search.Arithmetic.LexicalPlacement

@[expose] public section

namespace I3_276.Lexical

open OpenTuring.Compiler

export OpenTuring.Compiler.Lexical (Cont left right End)

abbrev Placed (c : Search.Code) := OpenTuring.Compiler.Lexical.Placed (Fin.val (n := 12)) c.row

namespace Placed

theorem inc {c : Search.Code} {i k} {r : (Fin 12)}
    (row : c.row i = some (.inc r.val (k .normal))) : Placed c (.op (.inc r)) i k :=
  OpenTuring.Compiler.Lexical.Placed.inc row

theorem dec {c : Search.Code} {i k} {r : (Fin 12)}
    (row : c.row i = some (.decNZ r.val (k (.escape 0)) (k .normal))) :
    Placed c (.op (.decNZ r)) i k :=
  OpenTuring.Compiler.Lexical.Placed.dec row

theorem halt {c : Search.Code} {i k}
    (row : c.row i = some .halt) : Placed c (.op .halt) i k :=
  OpenTuring.Compiler.Lexical.Placed.halt row

theorem seq {c : Search.Code} {p q i j k}
    (hp : Placed c p i (left k j)) (hq : Placed c q j (right k i)) :
    Placed c (.seq p q) i k :=
  OpenTuring.Compiler.Lexical.Placed.seq hp hq

end Placed

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

abbrev CodeMachine (c : Search.Code) :=
  OpenTuring.Compiler.Lexical.CodeMachine (M := M) (Fin.val (n := 12)) c.row

theorem placed_sound {c : Search.Code} {R : Nat → M → Prop} {H : Prop}
    (vm : CodeMachine c R H) {p i k} (placed : Placed c p i k)
    {s t : M} {out} (run : p.Runs out s t) (seen : R i s) : End R H k out t :=
  OpenTuring.Compiler.Lexical.placed_sound vm placed run seen

end I3_276.Lexical
