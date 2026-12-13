module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.ModelSchedulerInput
public import OpenTuring.Arithmetic.SchedulerMeasure
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

variable {count : Nat} [RegisterLayout (Fin count)]

open OpenTuring.Calculus.RelationEquations OpenTuring.Compiler
open OpenTuring.Compiler.Source (schedulerBudget schedulerBudget_definable schedulerBudget_tail schedulerBudget_next definableAllCons)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def schedulerCode (index pending current scratchWord : M) : M :=
  (Scheduler.mk index pending current scratchWord).store.code

theorem schedulerCode_definable : 𝚺ᴬ₁-Function₄ (schedulerCode (M := M)) := by
  letI := Store.writeCode_definable (M := M) np
  letI := Store.writeCode_definable (M := M) pl
  letI := Store.writeCode_definable (M := M) fr
  letI := Store.writeCode_definable (M := M) tmp
  have shape (n p g t : M) : schedulerCode n p g t =
      Store.writeCode tmp (Store.writeCode fr (Store.writeCode pl
        (Store.writeCode np (Store.code (fun _ : Fin count => (0 : M))) n) p) g) t := by
    simp [schedulerCode,Scheduler.store,Store.writeCode]
  change 𝚺ᴬ₁.Definable (fun v : Fin 5 → M => v 0 = schedulerCode (v 1) (v 2) (v 3) (v 4))
  simp only [shape]
  definability

end OpenTuring.Equational.SearchProgram
