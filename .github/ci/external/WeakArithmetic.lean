module
import Lean
import OpenTuring.Search.Arithmetic.CounterPrograms

/-! A three-register client whose guarded runs are certified in arbitrary
models of IΣ₁. No full PA model or set-theory interpretation is assumed. -/
set_option warningAsError true

open Lean in
run_cmd do
  for imported in (← getEnv).allImportedModuleNames do
    if [`OpenTuring.Arithmetic.Model.PA, `OpenTuring.ClassicalProof.Arithmetic.Models,
        `OpenTuring.Theory].any (·.isPrefixOf imported) then
      throwError "The guarded counter consumer imported a full theory adapter: {imported}"

namespace FutureConsumer

open OpenTuring OpenTuring.Compiler OpenTuring.Compiler.Source
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

private def guardedTransfer : Program (Fin 3) :=
  decrementIfPositive 0 (inc 2)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem guardedTransfer_zero (s : Store M (Fin 3)) (zero : s 0 = 0) :
    guardedTransfer.Runs .normal s.code s.code :=
  coded_decrementIfPositive_zero (s := s) zero

theorem guardedTransfer_positive (s : Store M (Fin 3)) (nonzero : s 0 ≠ 0) :
    let next := s.set 0 (s 0 - 1)
    guardedTransfer.Runs .normal s.code (next.set 2 (next 2 + 1)).code :=
  coded_decrementIfPositive_pos_normal (s := s) nonzero
    (coded_increment 2 (s.set 0 (s 0 - 1)))

end FutureConsumer
