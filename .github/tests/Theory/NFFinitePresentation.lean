module
import Lean
import OpenTuring.Theory.NF.FinitePresentation.WK.Internal

open Lean in
run_cmd do
  let forbidden := [
    `OpenTuring.SetTheory.Cantorian.Basic,
    `OpenTuring.SetTheory.Cantorian.Sentence,
    `OpenTuring.SetTheory.Cantorian.Extension,
    `OpenTuring.Theory.NF.CantorianSets,
    `OpenTuring.Theory.NF.FiniteAxioms.Cantorian,
    `OpenTuring.Theory.NF.FinitePresentation.Cantorian,
    `OpenTuring.Theory.NF.FinitePresentation.Foundation.Cantorian,
    `OpenTuring.Theory.NF.FinitePresentation.WK.CantorianProofs,
    `OpenTuring.Theory.ZF.Axioms]
  for imported in (← getEnv).header.moduleNames do
    if forbidden.contains imported then
      throwError "Pure finite NF presentation imported forbidden module {imported}"

open OpenTuring.Theory.NF OpenTuring.Logic.Membership

example : FinitePresentation.axioms.length = 16 := FinitePresentation.length_axioms

example {V : Type} {E : V → V → Prop} :
    SetModel E ↔ Nonempty V ∧ Theory.AssignmentValid FinitePresentation.Axiom E :=
  FinitePresentation.model_iff

example {p : Formula} (closed : Closed p) :
    Theory.Derives FinitePresentation.Axiom p ↔ OpenTuring.Theory.NF.Provable p :=
  FinitePresentation.derives_iff closed

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {p : V}
    (proof : Bootstrapping.Provable FinitePresentation.Foundation.theory p) :
    Bootstrapping.Provable FiniteAxioms.coreTheory p :=
  FinitePresentation.WK.internal_provable proof
