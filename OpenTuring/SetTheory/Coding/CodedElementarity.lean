module
public import OpenTuring.SetTheory.Coding.FormulaSyntax
public import OpenTuring.SetTheory.Coding.AssignmentTuples
public import OpenTuring.SetTheory.Coding.SetSatisfaction

@[expose] public section

open OpenTuring.OmegaInterpretation


open OpenTuring.SetTheory.Coding.FormulaWords (preservesSatisfactionDef)
namespace OpenTuring.SetTheory.Coding.SetAssignments

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def PreservesSatisfaction (d target j : V) : Prop :=
  ∀ word, IsFormulaWord word → ∀ i ∈ lh word,
    ∀ args, Tuple d args (nodeArity word i) → ∀ images, ReadsTuple j args images →
      (Satisfies d word i args ↔ Satisfies target word i images)

def CodedElementary (d j : V) : Prop :=
  j ∈ assignments d ∧ PreservesSatisfaction d d j

theorem preservesSatisfaction_defines :
    Defined (fun v : Fin 3 → V => PreservesSatisfaction (v 0) (v 1) (v 2)) preservesSatisfactionDef :=
  .mk fun v => by
    simp [preservesSatisfactionDef, PreservesSatisfaction, formulaWord_defines.iff,
      lh.defined.iff, arity_defines.iff, tuple_defines.iff, readsTuple_defines.iff, satisfies_defines.iff]

def codedElementaryDef : SetTheorySemisentence 2 :=
  “D j. !mapDef j D ∧ !preservesSatisfactionDef D D j”

theorem codedElementary_defines :
    Defined (fun v : Fin 2 → V => CodedElementary (v 0) (v 1)) codedElementaryDef :=
  .mk fun v => by
    have map : Defined (fun env : Fin 2 → V => IsMap (fun a b : V => a ∈ b) (env 1) (env 0)) mapDef :=
      .mk fun env => by rw [Matrix.fun_eq_vec_two env]; exact eval_mapDef _ _
    simp [codedElementaryDef, CodedElementary, map.iff, mem_universe, preservesSatisfaction_defines.iff]

end OpenTuring.SetTheory.Coding.SetAssignments
