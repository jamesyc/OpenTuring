module
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierLimitWellFounded
public import OpenTuring.Theory.I0.Iteration.Hulls.HullDiagram

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Recursion (sequenceFromRelation)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Each tail of a canonical hull sequence is computed from the
corresponding lower graph in the same inner model. -/
theorem hull_tail_history_exists (lower C S p seeds : V)
    (evolves : ∀ n ∈ (ω : V), znth seeds (SetTheory.succ n) = carrierLift lower (znth seeds n) (znth seeds n)) :
    ∃ history, CarrierTailHistory history ∧
      ∀ n ∈ (ω : V), CanonicalHullDiagram lower C S p (znth seeds n) (znth history n) := by
  let R (n maps : V) := CanonicalHullDiagram lower C S p (znth seeds n) maps
  let fields : Fin 6 → (Fin 2 → V) → V :=
    ![fun _ => lower, fun _ => C, fun _ => S, fun _ => p, fun v => znth seeds (v 0), fun v => v 1]
  have each (i : Fin 6) : (ℒₛₑₜ).DefinableFunction (fields i) := by
    fin_cases i <;> simp only [fields] <;> definability
  have defined : ℒₛₑₜ-relation[V] R := by
    exact (Definable.substitution (f := fields) (canonicalHullDiagram_defines (V := V)).to_definable each).of_iff fun v => by
      change R (v 0) (v 1) ↔ CanonicalHullDiagram (fields 0 v) (fields 1 v) (fields 2 v) (fields 3 v) (fields 4 v) (fields 5 v)
      rw [show fields 0 v = lower from rfl, show fields 1 v = C from rfl, show fields 2 v = S from rfl,
        show fields 3 v = p from rfl, show fields 4 v = znth seeds (v 0) from rfl, show fields 5 v = v 1 from rfl]
  have total (n : V) (_ : n ∈ (ω : V)) : ∃! maps, R n maps := by
    obtain ⟨c, carrier⟩ := canonical_carrier_diagram_exists lower C (znth seeds n)
    obtain ⟨h, hull, _⟩ := expand_carrier_diagram (S := S) (p := p) carrier
    exact ⟨h, hull, fun _ other => canonical_hull_diagram_unique other hull⟩
  obtain ⟨pool, contains⟩ := replacement_rel_exists_of_mem_existsUnique (ω : V) R total defined
  have bounded (n : V) (hn : n ∈ (ω : V)) : ∃! maps, maps ∈ pool ∧ R n maps := by
    obtain ⟨m, good, unique⟩ := total n hn
    exact ⟨m, ⟨(contains m).mpr ⟨n, hn, good⟩, good⟩, fun y hy => unique y hy.2⟩
  obtain ⟨h, _, _, _, reads⟩ := sequenceFromRelation (IsOrdinal.ω (V := V)) defined bounded
  refine ⟨h, ?_, reads⟩
  intro n hn i hi
  have tail := reads (SetTheory.succ n) (ω_succ_closed hn)
  change CanonicalHullDiagram lower C S p (znth seeds (SetTheory.succ n)) (znth h (SetTheory.succ n)) at tail
  rw [evolves n hn] at tail
  exact canonical_hull_diagram_tail (reads n hn) tail i hi

theorem canonical_hull_diagram_moves {j : V → V} (elementary : Elementary (fun a b : V => a ∈ b) j)
    {lower C S p seed maps tail : V} (fixLower : j lower = lower) (fixCarrier : j C = C)
    (fixStage : j S = S) (fixParameter : j p = p) (seedImage : j seed = carrierLift lower seed seed)
    (before : CanonicalHullDiagram lower C S p seed maps)
    (after : CanonicalHullDiagram lower C S p (carrierLift lower seed seed) tail) : j maps = tail := by
  have moved := (SetTheoryMap.relation elementary canonicalHullDiagram_defines ![lower,C,S,p,seed,maps]).mp before
  change CanonicalHullDiagram (j lower) (j C) (j S) (j p) (j seed) (j maps) at moved
  rw [fixLower, fixCarrier, fixStage, fixParameter, seedImage] at moved
  exact canonical_hull_diagram_unique moved after

end OpenTuring.Theory.I0.Iteration
