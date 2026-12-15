module
public import OpenTuring.RegisterMachine.Observable

/-! Cantor loop instruction graphs, independent of register semantics and
numbering. The execution proof supplies its own non-aliasing conditions. -/
@[expose] public section
namespace OpenTuring.RegisterMachine.Observable

variable {R L : Type}

structure PairRows (p : Program R L) (entry exit : L) (a b out : R) where
  first : L
  second : L
  test : L
  move : L
  credit : L
  finish : L
  debit : p entry = some (.dec b test first)
  incA : p first = some (.inc a second)
  incOut : p second = some (.inc out entry)
  guard : p test = some (.dec a exit move)
  transfer : p move = some (.dec a finish credit)
  back : p credit = some (.inc b move)
  bump : p finish = some (.inc out entry)

structure SplitRows (p : Program R L) (entry exit : L) (src a b : R) where
  first : L
  test : L
  wrap : L
  credit : L
  take : p entry = some (.dec src exit first)
  incB : p first = some (.inc b test)
  testA : p test = some (.dec a wrap entry)
  detach : p wrap = some (.dec b entry credit)
  back : p credit = some (.inc a wrap)

end OpenTuring.RegisterMachine.Observable
