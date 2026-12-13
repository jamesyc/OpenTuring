module
import OpenTuring.Calculus.SevenHead.Books.Basic

open OpenTuring.Calculus.SevenHead.Books

example {N : Type} {B : Sequences N} {K : Operators N} {T : Presentation N} {a f : N}
    (p : Proves B K T a) (q : Proves B K T (K.imp a f)) (label : N) :
    Proves B K T (K.all label f) :=
  (p.mp q).gen label
