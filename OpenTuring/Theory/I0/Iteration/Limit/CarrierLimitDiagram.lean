module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierLimit
public import OpenTuring.Theory.I0.Iteration.FiniteIteration

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (a b : V) => a ∈ b)

/-- The internal carrier-restriction sequence supplies the actual
membership-embedding diagram for the set limit. -/
theorem Witness.constructible_carrier_diagram {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (start : znth history 0 = (⟨U, graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧
      Advances X (znth history n) (znth history (SetTheory.succ n))) :
    letI := class_zf X
    let C := basePoint X
    ∃ f : ConstructiblePoint X, CanonicalCarrierDiagram (⋃ˢ C) C (⟨graph, w.proper⟩ : ConstructiblePoint X) f ∧
      CarrierSystem C f ∧ ∀ n ∈ (ω : ConstructiblePoint X),
        Restricts X (kpair.π₁ (znth history n.val)) X X (znth f n).val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  obtain ⟨f, _, _, canonical, restrictions⟩ := w.constructible_carrier_history closed start each
  have function (n : Point) (hn : n ∈ (ω : Point)) : znth f n ∈ C ^ C :=
    (class_function_iff (znth f n) C C).mpr (restrictions n hn).1
  refine ⟨f, canonical, ⟨function, ?_⟩, restrictions⟩
  intro n hn a ha b hb
  let g := znth f n
  have ambient : n.val ∈ (ω : V) := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show n.val ∈ (ω : Point).val from hn)
  obtain ⟨_, _, state⟩ := (each n.val ambient).1
  have view (x : Point) (hx : x ∈ C) : value g x = state.classMap x := by
    letI := IsFunction.of_mem (function n hn)
    have raw : At E g.val x.val (state.classMap x).val :=
      ((restrictions n hn).2 x.val hx _).mpr (state.classMap_at x)
    have edge := (class_at_iff g x (state.classMap x)).mpr raw
    exact OpenTuring.SetTheory.Graphs.value_of_entry ((at_iff_mem_kpair _ _ _).mp edge)
  have eq := state.classMap_elementary (.eq 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2) (![a, b] : Fin 2 → Point)
  have mem := state.classMap_elementary (.mem 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2) (![a, b] : Fin 2 → Point)
  change (a = b ↔ state.classMap a = state.classMap b) at eq
  change (a ∈ b ↔ state.classMap a ∈ state.classMap b) at mem
  change (a = b ↔ value g a = value g b) ∧ (a ∈ b ↔ value g a ∈ value g b)
  rw [view a ha, view b hb]
  exact ⟨eq, mem⟩

end OpenTuring.Theory.I0.Iteration
