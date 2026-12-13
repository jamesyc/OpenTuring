module
public import I3_276.Calibration.LexicalLayout
public import I3_276.Proof.ModelScheduler
public import I3_276.Proof.PackedIndependence
public import I3_276.Search.ModelProgram
public import I3_276.Search.SourceCode
@[expose] public section

open I3_276.Shared

open OpenTuring
namespace I3_276

open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Compiler
open OpenTuring.Equational.SearchProgram (schedulerCode)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Lexical

/-- A model-finite sequence of rounds with a final halting round reaches
the endpoint recognized by the flat code invariant. -/
theorem reaches_of_termination {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {c : Search.Code} {R : Nat → M → Prop} {H : Prop}
    (vm : CodeMachine c R H) {program i k} (placed : Placed c program i k)
    (loop : k .normal = i) {s : M} (entry : R i s) (stops : ModelScheduler.Terminates program s) : H := by
  obtain ⟨n,last,final,chain,stop⟩ := stops
  have reached : R i last := chain.last_holds (R i) (vm.definable i) entry
    (fun _ _ seen round => by simpa [End,loop] using placed_sound vm placed round seen)
  simpa [End] using placed_sound vm placed stop reached

end Lexical

/-- Concrete register-code simulation and entry data required by the final
assembly, with the halting goal fixed to the attached 276-state table. -/
def ModelBackend (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Prop :=
  ∃ R : Nat → M → Prop, Lexical.CodeMachine Search.sourceCode R
    ((Arithmetic.Machine.haltsDef machine).val.Evalb (![] : Fin 0 → M)) ∧
    R Search.sourceCode.entry (schedulerCode (0 : M) 0 0 0)

theorem codedCollapseAccepted_of_sourceProgram
    (total : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ModelScheduler.Total (M := M) ModelSearch.main)
    (precise : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ModelScheduler.Exact (M := M) ModelSearch.main)
    (placed : Lexical.Placed Search.sourceCode ModelSearch.main Search.sourceCode.entry (fun _ => Search.sourceCode.entry))
    (backend : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ModelBackend M) :
    CodedCollapseAccepted := by
  intro M _ _ collapse
  obtain ⟨R,vm,entry⟩ := backend M
  exact Lexical.reaches_of_termination vm placed rfl entry
    (ModelScheduler.terminates_of_selectorCollapse (total M) (precise M) collapse)

end I3_276
