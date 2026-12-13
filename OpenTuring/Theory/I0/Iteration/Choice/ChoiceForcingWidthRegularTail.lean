module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingShortSequences
public import OpenTuring.Theory.I0.WitnessAscent
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularSingular
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularSmall

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order one : V}
variable (tr : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (re : ∀ p ∈ Q, Refines order p p)
variable (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

/-- A tail closed through α carries the initial extension's range bound
to the final extension for every graph with checked domain α. -/
theorem closed_tail_preserves_bound (α : Ordinal V) (θ : V) (dc : HistoryChoice α.val)
    (closed : ClosedChoice.ClosedThrough Q order α)
    (bound : ∀ s ∈ θ ^ α.val, ∃ b ∈ θ, range s ⊆ b) :
    letI := generic_extension_zf tr G re inQ top
    ∀ f ∈ (check tr G re one θ) ^ (check tr G re one α.val),
      ∃ b ∈ check tr G re one θ, range f ⊆ b := by
  letI := generic_extension_zf tr G re inQ top
  let j := checkEmbedding tr G re inQ top
  intro f ff
  obtain ⟨s,sf,rfl⟩ := closed_sequence_is_ground tr G re inQ top α dc closed θ f ff
  obtain ⟨b,hb,cap⟩ := bound s sf
  have exactRange := j.map_onto (mem_function_range_of_mem_function sf) rfl
  exact ⟨j.toEmbedding b,(j.mem_iff _ _).mpr hb,exactRange.symm ▸ j.map_subset cap⟩

private def boundDef : SetTheorySemisentence 2 :=
  “a θ. ∀ f, !OpenTuring.SetTheory.Graphs.functionGraph f θ a → ∃ b ∈ θ, ∃ r, !range.dfn r f ∧ !isSubsetOf r b”

private theorem bound_defines : Defined (fun v : Fin 2 → V => ∀ f ∈ v 1 ^ v 0, ∃ b ∈ v 1, range f ⊆ b) boundDef :=
  .mk fun v => by simp [boundDef,OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,range.defined.iff,Subset.defined_isSubsetOf.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem range_bounds_equiv {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (e : V ≃ W)
    (edges : ∀ a b, a ∈ b ↔ e a ∈ e b) (a θ : V) :
    (∀ f ∈ θ ^ a, ∃ b ∈ θ, range f ⊆ b) ↔ ∀ f ∈ e θ ^ e a, ∃ b ∈ e θ, range f ⊆ b := by
  have h := OpenTuring.FirstOrder.MembershipFragment.equiv_realize e edges boundDef ![a,θ]
  exact (bound_defines.iff ![a,θ]).symm.trans (h.trans (bound_defines.iff (e ∘ ![a,θ])))

theorem regular_length_equiv {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (e : V ≃ W) (edges : ∀ a b, a ∈ b ↔ e a ∈ e b) (θ : V) :
    RegularLength θ ↔ RegularLength (e θ) := by
  constructor
  · intro h a ha
    have h' := (range_bounds_equiv e edges (e.symm a) θ).mp
      (h _ ((edges _ _).mpr (by simpa only [Equiv.apply_symm_apply] using ha)))
    simpa only [Equiv.apply_symm_apply] using h'
  · intro h a ha
    exact (range_bounds_equiv e edges a θ).mpr (h _ ((edges _ _).mp ha))

theorem history_choice_equiv {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (e : V ≃ W) (edges : ∀ a b, a ∈ b ↔ e a ∈ e b) (α : V) :
    HistoryChoice α ↔ HistoryChoice (e α) := by
  have h := OpenTuring.FirstOrder.MembershipFragment.equiv_realize e edges OrdinalChoice.formula ![α]
  have env : e ∘ ![α] = ![e α] := by
    funext i
    exact Fin.cases rfl (fun j => j.elim0) i
  rw [env] at h
  exact (OrdinalChoice.formula_eval α).symm.trans (h.trans (OrdinalChoice.formula_eval (e α)))

end OpenTuring.SetTheory.Forcing
