module
import OpenTuring.Compiler.Allocation

open OpenTuring (Store)

namespace StructuredAllocation

open OpenTuring.Compiler

def source : Program (Fin 1) := .seq (.op (.inc 0)) (.op (.inc 0))

def allocate (_ : Fin 1) : Fin 12 := 5

private theorem injective : Function.Injective allocate := fun _ _ _ => Subsingleton.elim _ _

private theorem sourceRuns : Executes source (fun _ => 0) .normal (fun _ => 2) := by
  let initial : Store Nat (Fin 1) := fun _ => 0
  let inc : Op (Fin 1) := .inc 0
  let middle := (inc.effect initial).2
  have last : (inc.effect middle).2 = (fun _ => 2) := by
    funext i
    have same : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [← last]
  exact .rightExit (.instruction inc initial) (.instruction inc middle) rfl

example (physical : Store Nat (Fin 12)) (agree : physical 5 = 0) :
    ∃ result, Executes (source.mapRegisters allocate) physical .normal result ∧
      result 5 = 2 ∧ result 8 = physical 8 := by
  obtain ⟨result, ran, same, frame⟩ :=
    sourceRuns.allocate_frame allocate injective physical (funext fun _ => agree)
  exact ⟨result, ran, congrFun same 0, frame 8 (by decide)⟩

def booleanProgram : Program Bool := .op (.decNZ true)

example : Executes booleanProgram (fun _ => 7) .normal (fun k => if k then 6 else 7) :=
  .instruction (.decNZ true) (fun _ => 7)

end StructuredAllocation
