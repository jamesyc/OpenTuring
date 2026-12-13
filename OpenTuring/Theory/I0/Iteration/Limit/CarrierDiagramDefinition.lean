module
public import OpenTuring.SetTheory.Recursion.FoundationIteration
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassRestrictions

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A carrier diagram is computed from one lower graph by the
canonical seed operation and its graph extension. -/
@[expose] def CanonicalCarrierDiagram (lower C seed maps : V) : Prop :=
  ∃ seeds, Seq seeds ∧ lh seeds = (ω : V) ∧ znth seeds 0 = seed ∧
    Seq maps ∧ lh maps = (ω : V) ∧
    ∀ n ∈ (ω : V), znth seeds (SetTheory.succ n) = carrierLift lower (znth seeds n) (znth seeds n) ∧
      znth maps n = carrierGraph lower C (znth seeds n)

def canonicalCarrierDiagramDef : SetTheorySemisentence 4 :=
  “low C seed maps. ∃ N z history,
    !isω N ∧ !isEmpty z ∧ :Seq history ∧ !lh.dfn N history ∧ !znth.dfn seed history z ∧
    :Seq maps ∧ !lh.dfn N maps ∧
    ∀ n ∈ N, ∃ p step next out,
      !succ.dfn step n ∧ !znth.dfn p history n ∧ !carrierLiftDef next low p p ∧ !znth.dfn next history step ∧
      !carrierGraphDef out low C p ∧ !znth.dfn out maps n”

theorem canonicalCarrierDiagram_defines :
    ℒₛₑₜ-relation₄[V] CanonicalCarrierDiagram via canonicalCarrierDiagramDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  exact .mk fun v => by simp [canonicalCarrierDiagramDef, CanonicalCarrierDiagram, empty.iff, ω.defined.iff,
    seq.defined.iff, lh.defined.iff, znth.defined.iff, succ.defined.iff, carrierLift_defines.iff,
    carrierGraph_defines.iff, zero_def, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const, eq_comm]

theorem sequence_of_natural_function (f : V → V) (defined : ℒₛₑₜ-function₁[V] f) :
    ∃ g, Seq g ∧ lh g = (ω : V) ∧ ∀ n ∈ (ω : V), znth g n = f n := by
  let g := OpenTuring.SetTheory.Graphs.functionGraphOver (ω : V) f defined
  have read (n : V) (hn : n ∈ (ω : V)) : (⟨n, f n⟩ₖ : V) ∈ g :=
    (OpenTuring.SetTheory.Graphs.functionGraphOver_apply _ _ _ n _).mpr ⟨hn, rfl⟩
  have function : g ∈ range g ^ (ω : V) := OpenTuring.SetTheory.Graphs.functionGraphOver_function _ _ _ _
    fun n hn => mem_range_of_kpair_mem (read n hn)
  have domain := domain_eq_of_mem_function function
  have seq : Seq g := ⟨IsFunction.of_mem function, ω, domain, inferInstance⟩
  exact ⟨g, seq, seq.lh_eq_of domain, fun n hn => seq.znth_eq_of_mem (read n hn)⟩

theorem canonical_carrier_diagram_exists (lower C seed : V) : ∃ maps, CanonicalCarrierDiagram lower C seed maps := by
  obtain ⟨f, defF, init, next⟩ := OpenTuring.SetTheory.Recursion.definable_iteration seed (fun p => carrierLift lower p p)
    (carrierLift_diagonal_definable lower)
  obtain ⟨seeds, seq, length, reads⟩ := sequence_of_natural_function f defF
  let graph (n : V) := carrierGraph lower C (f n)
  have defGraph : ℒₛₑₜ-function₁[V] graph := by
    letI := carrierGraph_definable lower C
    exact DefinableFunction₁.comp (F := carrierGraph lower C) defF
  obtain ⟨maps, mapSeq, mapLen, mapReads⟩ := sequence_of_natural_function graph defGraph
  refine ⟨maps, seeds, seq, length, (reads 0 zero_mem_ω).trans init, mapSeq, mapLen, fun n hn => ?_⟩
  rw [reads n hn, reads _ (ω_succ_closed hn), mapReads n hn]
  exact ⟨next n hn, rfl⟩

theorem canonical_carrier_diagram_unique {lower C seed maps other : V}
    (first : CanonicalCarrierDiagram lower C seed maps)
    (second : CanonicalCarrierDiagram lower C seed other) : maps = other := by
  obtain ⟨f, _, _, init, fm, fl, old⟩ := first
  obtain ⟨g, _, _, start, gm, gl, new⟩ := second
  let P (n : V) := znth f n = znth g n
  have same : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction P (by unfold P; definability)
    · exact init.trans start.symm
    · intro n hn prior
      change znth f n = znth g n at prior
      change znth f (SetTheory.succ n) = znth g (SetTheory.succ n)
      rw [(old n hn).1, (new n hn).1, prior]
  apply fm.lh_ext gm (fl.trans gl.symm)
  intro n a b atA atB
  have hn : n ∈ (ω : V) := fl ▸ fm.lt_lh_of_mem atA
  have eq : znth maps n = znth other n := by
    rw [(old n hn).2, (new n hn).2]
    exact congrArg (carrierGraph lower C) (same n hn)
  exact (fm.znth_eq_of_mem atA).symm.trans (eq.trans (gm.znth_eq_of_mem atB))

/-- Advancing the seed shifts the canonical diagram by one stage. -/
theorem canonical_carrier_diagram_tail {lower C seed maps tail : V}
    (before : CanonicalCarrierDiagram lower C seed maps)
    (after : CanonicalCarrierDiagram lower C (carrierLift lower seed seed) tail) :
    ∀ n ∈ (ω : V), znth tail n = znth maps (SetTheory.succ n) := by
  obtain ⟨f, _, _, first, _, _, old⟩ := before
  obtain ⟨g, _, _, init, _, _, new⟩ := after
  let P (n : V) := znth g n = znth f (SetTheory.succ n)
  have shift : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction P (by unfold P; definability)
    · change znth g 0 = znth f (SetTheory.succ 0)
      rw [init, (old 0 zero_mem_ω).1, first]
    · intro n hn prior
      change znth g n = znth f (SetTheory.succ n) at prior
      change znth g (SetTheory.succ n) = znth f (SetTheory.succ (SetTheory.succ n))
      rw [(new n hn).1, (old _ (ω_succ_closed hn)).1, prior]
  intro n hn
  rw [(new n hn).2, (old _ (ω_succ_closed hn)).2]
  exact congrArg (carrierGraph lower C) (shift n hn)

end OpenTuring.Theory.I0.Iteration
