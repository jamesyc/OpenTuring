module
public import OpenTuring.SetTheory.Supported.SupportedObjects
public import OpenTuring.SetTheory.Supported.AutomorphismFamily
public import OpenTuring.SetTheory.Actions.GroupActions

/-! The group action on preobjects is derived from the represented lower
graph actions. Their reversal law follows from identity and composition. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def preobjectActDef : SetTheorySemisentence 4 :=
  f“out families graph object. !movePreobjectDef out (!value.dfn families graph) object”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure LowerActionLaws (pool types books height families : V) : Prop where
  permutations : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
    Permutation (typeAt pool types beta) (value (value families graph) beta)
  identities : ∀ beta ∈ height, value (value families (SetTheory.identity (tokens pool height))) beta =
    SetTheory.identity (typeAt pool types beta)
  compositions : ∀ first ∈ automorphisms pool books height, ∀ second ∈ automorphisms pool books height,
    ∀ beta ∈ height, value (value families (SetTheory.compose first second)) beta =
      SetTheory.compose (value (value families first) beta) (value (value families second) beta)

noncomputable def preobjectAct (families graph object : V) : V := movePreobject (value families graph) object

theorem preobjectAct_defines : ℒₛₑₜ-function₃[V] (preobjectAct : V → V → V → V) via preobjectActDef :=
  .mk fun v => by simp [preobjectActDef, movePreobject_defines.iff, value.defined.iff, preobjectAct]

theorem preobjectAct_defined (families : V) : ℒₛₑₜ-function₂[V] (preobjectAct families) :=
  Language.DefinableFunction₃.comp (F := preobjectAct) (hF := preobjectAct_defines.to_definable)
    (Language.DefinableFunction.const families) (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

theorem preobject_groupAction {pool types books height families : V}
    (permutations : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      Permutation (typeAt pool types beta) (value (value families graph) beta))
    (identities : ∀ beta ∈ height, value (value families (SetTheory.identity (tokens pool height))) beta =
      SetTheory.identity (typeAt pool types beta))
    (compositions : ∀ first ∈ automorphisms pool books height, ∀ second ∈ automorphisms pool books height,
      ∀ beta ∈ height, value (value families (SetTheory.compose first second)) beta =
        SetTheory.compose (value (value families first) beta) (value (value families second) beta)) :
    GroupAction (tokens pool height) (automorphisms pool books height)
      (Preobject pool types height) (preobjectAct families) where
  preserves := fun graph graphIn _ formed => formed.move (permutations graph graphIn)
  identity := fun _ formed => movePreobject_identity identities formed
  compose := fun first firstIn second secondIn _ formed =>
    (movePreobject_compose (permutations first firstIn) (compositions first firstIn second secondIn) formed).symm

theorem preobject_lower_reverse {pool types books height families graph : V}
    (auto : Automorphism pool books height graph)
    (permutations : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      Permutation (typeAt pool types beta) (value (value families graph) beta))
    (identities : ∀ beta ∈ height, value (value families (SetTheory.identity (tokens pool height))) beta =
      SetTheory.identity (typeAt pool types beta))
    (compositions : ∀ first ∈ automorphisms pool books height, ∀ second ∈ automorphisms pool books height,
      ∀ beta ∈ height, value (value families (SetTheory.compose first second)) beta =
        SetTheory.compose (value (value families first) beta) (value (value families second) beta)) :
    ∀ beta ∈ height, value (value families (reverseGraph graph)) beta =
      reverseGraph (value (value families graph) beta) := by
  intro beta betaIn
  have graphIn := (mem_automorphisms ..).mpr auto
  have reverseIn := (mem_automorphisms ..).mpr auto.reverse
  have equation := compositions graph graphIn (reverseGraph graph) reverseIn beta betaIn
  rw [auto.permutation.compose_reverse, identities beta betaIn] at equation
  exact (permutations graph graphIn beta betaIn).inverse_of_compose
    (permutations _ reverseIn beta betaIn) equation.symm

theorem LowerActionLaws.action {pool types books height families : V}
    (laws : LowerActionLaws pool types books height families) :
    GroupAction (tokens pool height) (automorphisms pool books height)
      (Preobject pool types height) (preobjectAct families) :=
  preobject_groupAction laws.permutations laws.identities laws.compositions

theorem LowerActionLaws.reversed {pool types books height families graph : V}
    (laws : LowerActionLaws pool types books height families) (auto : Automorphism pool books height graph) :
    ∀ beta ∈ height, value (value families (reverseGraph graph)) beta =
      reverseGraph (value (value families graph) beta) :=
  preobject_lower_reverse auto laws.permutations laws.identities laws.compositions

end OpenTuring.SetTheory.Supported
