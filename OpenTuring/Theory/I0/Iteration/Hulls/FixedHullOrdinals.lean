module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Hulls.HullRestriction
public import OpenTuring.Theory.I0.Iteration.Hulls.HullStability
public import OpenTuring.Theory.I0.Iteration.Hulls.HullTailHistory
public import OpenTuring.Theory.I0.Iteration.Hulls.StableHullIteration

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every ordinal represented in a fixed hull is eventually fixed by
the actual finite iteration. The bound is a natural of the model. -/
theorem Witness.fixed_hull_ordinals_stabilize {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (start : znth history 0 = (⟨U, graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧
      Advances X (znth history n) (znth history (SetTheory.succ n))) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    ∀ index p : Point,
      (∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n)) index.val index.val) →
      (∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n)) p.val p.val) →
      let S := relativeConstructibleStage C index
      let H := definableHull (insert p (insert C C)) S
      ∀ a ∈ H, IsOrdinal a → ∃ n ∈ (ω : Point), ∀ m ∈ (ω : Point), n ∈ m →
        MapAt X (kpair.π₁ (znth history m.val)) a.val a.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let low := ⋃ˢ C
  dsimp only
  intro index p indexFixed parametersFixed
  let S := relativeConstructibleStage C index
  let H := definableHull (insert p (insert C C)) S
  obtain ⟨maps, canonical, system, reads⟩ := w.constructible_fixed_hull_diagram closed start each index p
    indexFixed parametersFixed
  obtain ⟨seeds, _, _, firstSeed, seedData⟩ := w.constructible_seed_history closed start each
  obtain ⟨tails, shifts, tailData⟩ := hull_tail_history_exists low C S p seeds (fun n hn => (seedData n hn).2)
  have first : znth tails 0 = maps := by
    have atZero := tailData 0 zero_mem_ω
    rw [firstSeed] at atZero
    exact canonical_hull_diagram_unique atZero canonical
  have advance (n : Point) (hn : n ∈ (ω : Point)) (a : Point)
      (least : LeastUnstableOrdinal H (znth tails n) a) :
      LeastUnstableOrdinal H (znth tails (SetTheory.succ n)) (value (znth (znth tails n) 0) a) := by
    have raw : n.val ∈ (ω : V) := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show n.val ∈ (ω : Point).val from hn)
    obtain ⟨_, _, state⟩ := (each n.val raw).1
    let j := state.classMap
    have stateClosed : OpenTuring.SetTheory.Rank.SuccClosed state.heightOrdinal.toOrdinal :=
      (show state.heightOrdinal.toOrdinal = w.heightOrdinal.toOrdinal from Ordinal.ext rfl).symm ▸ closed
    let seed : Point := ⟨kpair.π₂ (znth history n.val), state.proper⟩
    have seedName : znth seeds n = seed := Subtype.ext (seedData n hn).1
    have seedIn : seed ∈ C := state.seed_mem_carrier stateClosed
    have atSeed : j seed = carrierLift low seed seed := state.carrier_lift_value stateClosed seed seedIn
    have fixesIndex : j index = index := Subtype.ext (state.classMap_value index index.val (indexFixed n.val raw))
    have fixesP : j p = p := Subtype.ext (state.classMap_value p p.val (parametersFixed n.val raw))
    have fixesS : j S = S := fixes_constructible_stage state.classMap_elementary state.classMap_carrier fixesIndex
    have fixesH : j H = H := state.classMap_fixes_definable_hull fixesS fixesP
    have current := tailData n hn
    rw [seedName] at current
    have after := tailData (SetTheory.succ n) (ω_succ_closed hn)
    rw [(seedData n hn).2, seedName] at after
    have moves := canonical_hull_diagram_moves state.classMap_elementary state.classMap_lower
      state.classMap_carrier fixesS fixesP atSeed current after
    have leastMoves := least_unstable_moves state.classMap_elementary fixesH moves least
    have head := (carrier_tail_facts H n hn tails shifts).1
    rw [first] at head
    letI := IsFunction.of_mem (system.function n hn)
    have atA : value (znth maps n) a = j a :=
      OpenTuring.SetTheory.Graphs.value_of_entry ((reads n hn a least.1.1 _).mpr (state.classMap_at a))
    rwa [← head, atA]
  have stable := fixed_hull_ordinals_eventually_stable shifts advance
  intro a ha ordinal
  obtain ⟨n, hn, fixed⟩ := stable a ha ordinal
  refine ⟨n, hn, fun m hm later => ?_⟩
  letI := IsFunction.of_mem (system.function m hm)
  obtain ⟨b, _, entry⟩ := exists_of_mem_function (system.function m hm) a ha
  have read := fixed m hm later
  rw [first, OpenTuring.SetTheory.Graphs.value_of_entry entry] at read
  subst b
  exact (reads m hm a ha a).mp entry

end OpenTuring.Theory.I0.Iteration
