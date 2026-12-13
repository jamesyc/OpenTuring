module
public import OpenTuring.SetTheory.Classes.CodedSatisfaction

open OpenTuring.Logic.Membership
@[expose] public section

/-!
# The Berkeley cardinal sentence

Berkeley existence is expressed by set-coded self-embeddings and the shared
internal satisfaction formula over arbitrary transitive sets.

Reference: Bagaria, Koellner and Woodin, Large Cardinals Beyond Choice (2019),
Definition 3.4. The witness is required to be an infinite initial ordinal,
so the empty ordinal cannot satisfy a vacuous critical-point condition.
-/

namespace OpenTuring.Theory.Berkeley
open OpenTuring.Logic.Membership.UncheckedSetFormula

/-- A set-coded bijection; functionality and range bounds come from the shared
function-graph definition, not an external Lean choice function. -/
def bijection (graph domain range : Nat) : UncheckedSetFormula :=
  allOf [functionInto graph domain range,
    eachIn range fun y => someIn domain fun x => graphValue graph x y,
    eachIn domain fun x => eachIn domain fun y => every fun z =>
      implies (both (graphValue graph x z) (graphValue graph y z)) (eq x y)]

/-- An initial ordinal, using only membership-language set quantifiers. -/
def initialOrdinal (delta : Nat) : UncheckedSetFormula :=
  both (ordinal delta)
    (eachIn delta fun alpha => every fun graph => neg (bijection graph alpha delta))

/-- The embedding fixes every ordinal below kappa and moves kappa itself.
Transitivity of the domain and kappa < delta in the caller put these points
inside the embedding's domain. -/
def criticalPoint (embedding kappa : Nat) : UncheckedSetFormula :=
  both (eachIn kappa fun alpha => graphValue embedding alpha alpha)
    (someSet fun image => both (graphValue embedding kappa image) (neg (eq kappa image)))

/-- Uniform internal elementarity is inherited from the shared truth-set
construction. The definition accepts an arbitrary set as its domain; this formula imposes no rank equation. -/
def berkeleyAt (omega delta : Nat) : UncheckedSetFormula :=
  allOf [omegaSet omega, initialOrdinal delta, subset omega delta,
    every fun domain => implies (both (transitive domain) (mem delta domain))
      (eachIn delta fun eta => someSet fun embedding => someIn delta fun kappa =>
        allOf [mem eta kappa, functionInto embedding domain domain,
          internallyElementaryOn omega domain embedding, criticalPoint embedding kappa])]

def berkeleyAxiom : Formula := (someSet fun omega => someSet fun delta => berkeleyAt omega delta) 0

set_option maxRecDepth 32768 in
theorem berkeleyAxiom_closed : Closed berkeleyAxiom :=
  (checkBound_sound _ _).mp (by decide +kernel)

end OpenTuring.Theory.Berkeley
