module
import OpenTuring.Logic.NameMap
import OpenTuring.Logic.AxiomSet

set_option warningAsError true

namespace FutureConsumer
open OpenTuring.Logic (AxiomSet)
open OpenTuring.Logic.Membership
open OpenTuring.Logic.FirstOrder.Expanded

-- A language with an additional membership-independent relation and named points.
-- This is an expanded-language axiom package, not a new separation schema for ZF.
private inductive Marker
  | source | destination

private def pointsConnected : Formula Marker :=
  .order (.named .source) (.named .destination)

example : Bound pointsConnected 0 := ⟨trivial, trivial⟩

theorem named_extension_iff {V : Type} (E G : V → V → Prop) (names : Marker → V)
    (base : AxiomSet (Formula Marker)) :
    (∀ p, AxiomSet.adjoin base pointsConnected p → ∀ env, eval E G names p env) ↔
      (∀ p, base p → ∀ env, eval E G names p env) ∧
        G (names .source) (names .destination) := by
  rw [AxiomSet.forall_adjoin_iff]
  exact and_congr_right fun _ =>
    ⟨fun h => h (fun _ => names .source), fun h _ => h⟩

-- Renaming the external symbols preserves the relation's reading.
theorem renamed_connection {X : Type u} {V : Type v}
    (E G : V → V → Prop) (names : X → V) (rename : Marker → X) (env : Nat → V) :
    eval E G names (pointsConnected.mapNames rename) env ↔
      G (names (rename .source)) (names (rename .destination)) :=
  mapNames_eval E G pointsConnected rename names env

end FutureConsumer
