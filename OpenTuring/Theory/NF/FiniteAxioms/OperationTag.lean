module

/-! Wire assignments shared by the finite syntax and its interpretations.
The core clauses use 0--17. Singleton image (18) is used by the extension;
19--21 are reserved. Keep the numbers fixed for existing certificates. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.OperationTag

abbrev singleton : Fin 32 := 0
abbrev unordered : Fin 32 := 1
abbrev inter : Fin 32 := 2
abbrev compl : Fin 32 := 3
abbrev liftPair : Fin 32 := 4
abbrev liftSecond : Fin 32 := 5
abbrev liftFirst : Fin 32 := 6
abbrev rightCylinder : Fin 32 := 7
abbrev allSlice : Fin 32 := 8
abbrev converse : Fin 32 := 9
abbrev singletonClass : Fin 32 := 10
abbrev subsetRelation : Fin 32 := 11
abbrev differenceWitness : Fin 32 := 12
abbrev first : Fin 32 := 13
abbrev second : Fin 32 := 14
abbrev extract : Fin 32 := 15
abbrev sliceWitness : Fin 32 := 16
abbrev subsetWitness : Fin 32 := 17

abbrev singletonImage : Fin 32 := 18

abbrev graph : Fin 32 := 22
abbrev flag (i : Fin 3) : Fin 32 := ⟨23 + i.val, by omega⟩
abbrev argument0 : Fin 32 := 26
abbrev singleton0 : Fin 32 := 27
abbrev argument1 : Fin 32 := 28
abbrev singleton1 : Fin 32 := 29
abbrev argument2 : Fin 32 := 30
abbrev singleton2 : Fin 32 := 31

end OpenTuring.Theory.NF.FiniteAxioms.OperationTag
