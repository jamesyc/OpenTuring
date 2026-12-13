module
public import OpenTuring.SetTheory.Recursion.FoundationIteration
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierDiagramDefinition
public import OpenTuring.Theory.I0.Iteration.Ultrapower.SuccessorMeasure
public import Mathlib.Tactic.FinCases

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructible_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines)

open OpenTuring.SetTheory.Classes (relativeConstructibleDef)

open OpenTuring.SetTheory.Rank

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I0
open OpenTuring.SetTheory.Rank (evenOrdinalDef)
open OpenTuring.SetTheory.Classes (constructibleUltrafilterDef)

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Read the six witness fields as parameters to the axiom body.
This is a statement about the model's sets, so it can be used in
internal natural-number recursion. -/
def witnessDataDef : SetTheorySemisentence 6 :=
  “lambda kappa lower X U graph.
    !evenOrdinalDef lambda ∧ !IsOrdinal.dfn kappa ∧ kappa ∈ lambda ∧
    !cumulativeLevelDef lower lambda ∧ (∃ upper, !succ.dfn upper lambda ∧ !cumulativeLevelDef X upper) ∧
    !constructibleUltrafilterDef X U ∧ !realizesUltrapowerDef X U ∧
    !ultrapowerEmbeddingDef X U X X ∧ !ultrapowerEmbeddingDef X U lambda lambda ∧
    ¬!ultrapowerEmbeddingDef X U kappa kappa ∧
    (∀ a ∈ kappa, !ultrapowerEmbeddingDef X U a a) ∧
    !ultrapowerRestrictionDef X U lower lower graph ∧ !relativeConstructibleDef X graph ∧
    !elementaryOnConstructibleStagesDef X U”

theorem witnessData_defines :
    Defined (fun v : Fin 6 → V => Witness (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) witnessDataDef := by
  refine .mk fun v => ?_
  have reading (X U D graph : V) : ultrapowerRestrictionDef.Eval (X :> U :> D :> D :> fun _ : Fin 1 => graph) Empty.elim ↔
      I0.Restricts X U D D graph := by
    simpa only [Matrix.vec_single_eq_const] using I0.restriction_eval X U D D graph
  have exactFields : witnessDataDef.Evalb v ↔
      evenOrdinalDef.Evalb ![v 0] ∧ IsOrdinal (v 1) ∧ v 1 ∈ v 0 ∧ v 2 = cumulativeLevel (v 0) ∧
      v 3 = cumulativeLevel (SetTheory.succ (v 0)) ∧ constructibleUltrafilterDef.Evalb ![v 3, v 4] ∧
      realizesUltrapowerDef.Evalb ![v 3, v 4] ∧ MapAt (v 3) (v 4) (v 3) (v 3) ∧
      MapAt (v 3) (v 4) (v 0) (v 0) ∧ ¬MapAt (v 3) (v 4) (v 1) (v 1) ∧
      (∀ i ∈ v 1, MapAt (v 3) (v 4) i i) ∧ I0.Restricts (v 3) (v 4) (v 2) (v 2) (v 5) ∧
      RelativeConstructible (v 3) (v 5) ∧ elementaryOnConstructibleStagesDef.Evalb ![v 3, v 4] := by
    simp [witnessDataDef, reading, MapAt, IsOrdinal.defined.iff, cumulativeLevel_defines.iff,
      succ.defined.iff, relativeConstructible_defines.iff, Matrix.vec_single_eq_const,
      Matrix.comp_vecCons', Function.comp_def]
  exact exactFields.trans ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ =>
    ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩, fun w =>
    ⟨w.even, w.criticalOrdinal, w.below, w.lowerLevel, w.carrier, w.ultrafilter, w.collapse,
      w.fixesCarrier, w.fixesHeight, w.movesCritical, w.fixesBelow, w.restriction, w.proper, w.stages⟩⟩

/-- A pair of an ultrapower measure and its proper lower graph. The
critical point is determined by the witness and need not be stored. -/
@[expose] def IterationState (height W X p : V) : Prop :=
  p = (⟨kpair.π₁ p, kpair.π₂ p⟩ₖ : V) ∧
    ∃ κ, Witness height κ W X (kpair.π₁ p) (kpair.π₂ p)

theorem iterationFields_definable (height W X : V) :
    ℒₛₑₜ-relation[V] (fun κ p => Witness height κ W X (kpair.π₁ p) (kpair.π₂ p)) := by
  let fields : Fin 6 → (Fin 2 → V) → V :=
    ![fun _ => height, fun v => v 0, fun _ => W, fun _ => X,
      fun v => kpair.π₁ (v 1), fun v => kpair.π₂ (v 1)]
  have each (i : Fin 6) : (ℒₛₑₜ).DefinableFunction (fields i) := by
    fin_cases i <;> simp only [fields] <;> definability
  exact (Definable.substitution (f := fields) (witnessData_defines (V := V)).to_definable each).of_iff fun v => by
    change Witness height (v 0) W X (kpair.π₁ (v 1)) (kpair.π₂ (v 1)) ↔
      Witness (fields 0 v) (fields 1 v) (fields 2 v) (fields 3 v) (fields 4 v) (fields 5 v)
    rw [show fields 0 v = height from rfl, show fields 1 v = v 0 from rfl, show fields 2 v = W from rfl,
      show fields 3 v = X from rfl, show fields 4 v = kpair.π₁ (v 1) from rfl,
      show fields 5 v = kpair.π₂ (v 1) from rfl]

private theorem iterationState_definable (height W X : V) : ℒₛₑₜ-predicate[V] (IterationState height W X) := by
  have shape : (ℒₛₑₜ).Definable (fun v : Fin 1 → V => v 0 = (⟨kpair.π₁ (v 0), kpair.π₂ (v 0)⟩ₖ : V)) := by
    definability
  exact shape.and (Definable.exs (iterationFields_definable height W X))

/-- The successor measure is determined by the moved seed and the
next embedding's action on constructible subsets. -/
@[expose] def Advances (X p q : V) : Prop :=
  q = (⟨kpair.π₁ q, kpair.π₂ q⟩ₖ : V) ∧
    MapAt X (kpair.π₁ p) (kpair.π₂ p) (kpair.π₂ q) ∧
    ∀ A, A ∈ kpair.π₁ q ↔ A ⊆ X ∧ RelativeConstructible X A ∧
      ∃ B, NextMapAt X (kpair.π₁ p) A B ∧ kpair.π₂ q ∈ B

private theorem advances_definable (X : V) : ℒₛₑₜ-relation[V] (Advances X) := by
  letI := mapAt_definable_with_measure X
  letI := nextMapAt_definable_with_measure X
  letI := (relativeConstructible_defines (V := V)).to_definable
  unfold Advances
  definability

private theorem advances_unique {height κ W X U graph q r : V} (w : Witness height κ W X U graph)
    (first : Advances X (⟨U, graph⟩ₖ : V) q) (second : Advances X (⟨U, graph⟩ₖ : V) r) : q = r := by
  let s : ConstructiblePoint X := ⟨graph, w.proper⟩
  have atQ : MapAt X U graph (kpair.π₂ q) := by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using first.2.1
  have atR : MapAt X U graph (kpair.π₂ r) := by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using second.2.1
  have seed : kpair.π₂ q = kpair.π₂ r :=
    (w.classMap_value s _ atQ).symm.trans (w.classMap_value s _ atR)
  have measure : kpair.π₁ q = kpair.π₁ r := by
    apply mem_ext_iff.mpr
    intro A
    have reads := first.2.2 A
    rw [seed] at reads
    exact reads.trans (second.2.2 A).symm
  exact first.1.trans ((congrArg₂ kpair measure seed).trans second.1.symm)

private theorem advances_pair {X U graph μ seed : V}
    (mapped : MapAt X U graph seed)
    (measured : ∀ A, A ∈ μ ↔ A ⊆ X ∧ RelativeConstructible X A ∧
      ∃ B, NextMapAt X U A B ∧ seed ∈ B) :
    Advances X (⟨U, graph⟩ₖ : V) (⟨μ, seed⟩ₖ : V) := by
  refine ⟨by simp, ?_, ?_⟩
  · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using mapped
  · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using measured

/-- The canonical successor fields determine both its exact witness
and its agreement with the next map. -/
theorem Witness.witness_of_advance {height κ W X U graph q : V}
    (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (advance : Advances X (⟨U, graph⟩ₖ : V) q) :
    ∃ ν, Witness height ν W X (kpair.π₁ q) (kpair.π₂ q) ∧ MapAt X U κ ν ∧
      ∀ a b, RelativeConstructible X a → (MapAt X (kpair.π₁ q) a b ↔ NextMapAt X U a b) := by
  letI := class_zf X
  obtain ⟨ν, μ, seed, next, critical, mapped, measured, maps⟩ := w.successor_witness closed
  have known : q = (⟨μ, seed⟩ₖ : V) := advances_unique w advance (advances_pair mapped measured)
  refine ⟨ν, ?_, critical, fun a b ha => ?_⟩
  · simpa only [known, kpair.π₁_kpair, kpair.π₂_kpair] using next
  · simpa only [known, kpair.π₁_kpair] using maps (⟨a, ha⟩ : ConstructiblePoint X) b

/-- Consecutive maps commute on the image of the earlier map. This
is the coherence equation for finite iteration. -/
theorem Witness.advance_commutes {height κ W X U graph q a b c : V}
    (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (advance : Advances X (⟨U, graph⟩ₖ : V) q) (known : RelativeConstructible X a)
    (first : MapAt X U a b) (second : MapAt X U b c) :
    MapAt X (kpair.π₁ q) b c := by
  letI := class_zf X
  obtain ⟨_, _, _, maps⟩ := w.witness_of_advance closed advance
  let x : ConstructiblePoint X := ⟨a, known⟩
  let y := w.classMap x
  have atB : y.val = b := w.classMap_value x b first
  have atY : MapAt X U y.val c := atB.symm ▸ second
  have atC : (w.classMap y).val = c := w.classMap_value y c atY
  have commutes : NextMapAt X U y.val c := atC ▸ w.next_value_commutes closed x
  have edge := (maps y.val c y.property).mpr commutes
  rwa [atB] at edge

private theorem iterationState_steps {height W X p : V}
    (closed : ∀ γ : Ordinal V, γ.val = height → OpenTuring.SetTheory.Rank.SuccClosed γ)
    (present : IterationState height W X p) :
    ∃! q, IterationState height W X q ∧ Advances X p q := by
  obtain ⟨shape, κ, w⟩ := present
  letI := class_zf X
  let U := kpair.π₁ p
  let graph := kpair.π₂ p
  have before : Witness height κ W X U graph := w
  obtain ⟨ν, μ, seed, succ, _, mapped, measured, _⟩ :=
    before.successor_witness (closed before.heightOrdinal.toOrdinal rfl)
  let q : V := ⟨μ, seed⟩ₖ
  have state : IterationState height W X q := by
    refine ⟨by simp [q], ν, ?_⟩
    simpa only [q, kpair.π₁_kpair, kpair.π₂_kpair] using succ
  have canonical : Advances X (⟨U, graph⟩ₖ : V) q := advances_pair mapped measured
  have step : Advances X p q := Eq.mpr (congrArg (fun t : V => Advances X t q) shape) canonical
  refine ⟨q, ⟨state, step⟩, fun r hr => ?_⟩
  have atR : Advances X (⟨U, graph⟩ₖ : V) r := Eq.mp (congrArg (fun t : V => Advances X t r) shape) hr.2
  exact advances_unique before atR canonical

/-- Construct the full sequence of finite iterates on the natural
numbers of the set model, with the successor equation holding at
every index of that sequence. -/
theorem Witness.iteration_history {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    ∃ f : V, Seq f ∧ lh f = (ω : V) ∧ znth f 0 = (⟨U, graph⟩ₖ : V) ∧
      ∀ n ∈ (ω : V), IterationState height W X (znth f n) ∧
        Advances X (znth f n) (znth f (SetTheory.succ n)) := by
  let init : V := ⟨U, graph⟩ₖ
  let valid := IterationState height W X
  let R (a b : V) := (valid a ∧ valid b ∧ Advances X a b) ∨ (¬valid a ∧ b = init)
  have invariant : ∀ γ : Ordinal V, γ.val = height → OpenTuring.SetTheory.Rank.SuccClosed γ := by
    intro γ name
    have same : γ = w.heightOrdinal.toOrdinal := Ordinal.ext name
    exact same.symm ▸ closed
  have next (a : V) : ∃! b, R a b := by
    by_cases ha : valid a
    · obtain ⟨b, good, unique⟩ := iterationState_steps invariant ha
      refine ⟨b, .inl ⟨ha, good⟩, fun c hc => ?_⟩
      exact unique c ((hc.resolve_right (fun h => h.1 ha)).2)
    · exact ⟨init, .inr ⟨ha, rfl⟩, fun c hc => (hc.resolve_left (fun h => ha h.1)).2⟩
  let step (a : V) := Classical.choose! (next a)
  have reads (a b : V) : b = step a ↔ R a b := Classical.choose!_eq_iff_right (next a)
  have stepDef : ℒₛₑₜ-function₁[V] step := by
    have validDef := iterationState_definable height W X
    have advanceDef := advances_definable X
    have graph : ℒₛₑₜ-relation[V] (fun b a => R a b) := by unfold R valid; definability
    exact graph.of_iff fun v => reads (v 1) (v 0)
  obtain ⟨r, defined, start, grows⟩ := OpenTuring.SetTheory.Recursion.definable_iteration init step stepDef
  have stepGood (a : V) (ha : valid a) : valid (step a) ∧ Advances X a (step a) :=
    (((reads a (step a)).mp rfl).resolve_right (fun h => h.1 ha)).2
  have all : ∀ n ∈ (ω : V), valid (r n) := by
    have pred : ℒₛₑₜ-predicate[V] (fun n => valid (r n)) := by
      letI := iterationState_definable height W X
      exact DefinablePred.comp (P := valid) defined
    apply naturalNumber_induction (fun n => valid (r n)) pred
    · rw [start]
      exact ⟨by simp [init], κ, by simpa only [init, kpair.π₁_kpair, kpair.π₂_kpair] using w⟩
    · intro n hn now
      rw [grows n hn]
      exact (stepGood _ now).1
  let f := OpenTuring.SetTheory.Graphs.functionGraphOver (ω : V) r defined
  have hit (n : V) (hn : n ∈ (ω : V)) : (⟨n, r n⟩ₖ : V) ∈ f :=
    (OpenTuring.SetTheory.Graphs.functionGraphOver_apply _ _ _ n _).mpr ⟨hn, rfl⟩
  have function : f ∈ range f ^ (ω : V) :=
    OpenTuring.SetTheory.Graphs.functionGraphOver_function _ _ _ _ fun n hn => mem_range_of_kpair_mem (hit n hn)
  have domain := domain_eq_of_mem_function function
  have seq : Seq f := ⟨IsFunction.of_mem function, ω, domain, inferInstance⟩
  have entry (n : V) (hn : n ∈ (ω : V)) : znth f n = r n := seq.znth_eq_of_mem (hit n hn)
  refine ⟨f, seq, seq.lh_eq_of domain, (entry 0 zero_mem_ω).trans start, fun n hn => ?_⟩
  rw [entry n hn, entry _ (ω_succ_closed hn), grows n hn]
  exact ⟨all n hn, (stepGood _ (all n hn)).2⟩

/-- The lower graphs of the finite iterates form a sequence inside
the constructible class. They can be recovered from the first lower
graph without the ambient sequence of measures. -/
theorem Witness.constructible_seed_history {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (start : znth history 0 = (⟨U, graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧
      Advances X (znth history n) (znth history (SetTheory.succ n))) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let lower := ⋃ˢ basePoint X
    let seed : Point := ⟨graph, w.proper⟩
    ∃ f : Point, Seq f ∧ lh f = (ω : Point) ∧ znth f 0 = seed ∧
      ∀ n ∈ (ω : Point), (znth f n).val = kpair.π₂ (znth history n.val) ∧
        znth f (SetTheory.succ n) = carrierLift lower (znth f n) (znth f n) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let lower := ⋃ˢ C
  let seed : Point := ⟨graph, w.proper⟩
  obtain ⟨r, defined, init, step⟩ := OpenTuring.SetTheory.Recursion.definable_iteration seed (fun a => carrierLift lower a a)
    (carrierLift_diagonal_definable lower)
  let f := OpenTuring.SetTheory.Graphs.functionGraphOver (ω : Point) r defined
  have entry (n : Point) (hn : n ∈ (ω : Point)) : (⟨n, r n⟩ₖ : Point) ∈ f :=
    (OpenTuring.SetTheory.Graphs.functionGraphOver_apply _ _ _ _ _).mpr ⟨hn, rfl⟩
  have fn : f ∈ range f ^ (ω : Point) := OpenTuring.SetTheory.Graphs.functionGraphOver_function _ _ _ _
    fun n hn => mem_range_of_kpair_mem (entry n hn)
  have domain := domain_eq_of_mem_function fn
  have seq : Seq f := ⟨IsFunction.of_mem fn, ω, domain, inferInstance⟩
  have readPoint (i : Point) (hi : i ∈ (ω : Point)) : znth f i = r i :=
    seq.znth_eq_of_mem (entry i hi)
  have read (i : Point) (hi : i ∈ (ω : Point)) : znth f.val i.val = (r i).val :=
    (class_znth_val f i).symm.trans (congrArg Subtype.val (readPoint i hi))
  let P (n : V) := znth f.val n = kpair.π₂ (znth history n)
  have definedP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have all : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction P definedP
    · have first := read 0 zero_mem_ω
      have zeroVal : (0 : Point).val = (0 : V) := TransitiveClass.ofNat_val 0
      rw [init, zeroVal] at first
      change znth f.val 0 = kpair.π₂ (znth history 0)
      rw [start, kpair.π₂_kpair]
      exact first
    · intro n hn prior
      have nIn : n ∈ (ω : Point).val := ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)).symm ▸ hn
      let i : Point := ⟨n, class_mem (ω : Point).property nIn⟩
      have hi : i ∈ (ω : Point) := nIn
      let p := znth history n
      obtain ⟨_, a, old⟩ := (each n hn).1
      let s : Point := ⟨kpair.π₂ p, old.proper⟩
      have rName : r i = s := Subtype.ext ((read i hi).symm.trans prior)
      have oldClosed : OpenTuring.SetTheory.Rank.SuccClosed old.heightOrdinal.toOrdinal :=
        (show old.heightOrdinal.toOrdinal = w.heightOrdinal.toOrdinal from Ordinal.ext rfl).symm ▸ closed
      have evaluates := old.carrier_lift_value oldClosed s (old.seed_mem_carrier oldClosed)
      have next : MapAt X (kpair.π₁ p) s.val (kpair.π₂ (znth history (SetTheory.succ n))) :=
        (each n hn).2.2.1
      have same := old.classMap_value s _ next
      have rValue : (r (SetTheory.succ i)).val = kpair.π₂ (znth history (SetTheory.succ n)) := by
        rw [step i hi, rName]
        exact (congrArg Subtype.val evaluates).symm.trans same
      have raw : (SetTheory.succ i).val = SetTheory.succ n := TransitiveClass.succ_val i
      have observed := read (SetTheory.succ i) (ω_succ_closed hi)
      change znth f.val (SetTheory.succ n) = kpair.π₂ (znth history (SetTheory.succ n))
      rw [raw] at observed
      exact observed.trans rValue
  refine ⟨f, seq, seq.lh_eq_of domain, (readPoint 0 zero_mem_ω).trans init, fun n hn => ⟨?_, ?_⟩⟩
  · exact (class_znth_val f n).trans (all n.val
      ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show n.val ∈ (ω : Point).val from hn)))
  · rw [readPoint _ (ω_succ_closed hn), readPoint n hn, step n hn]

/-- The constructible model contains the sequence of carrier
restrictions used to form its set-sized direct limit. -/
theorem Witness.constructible_carrier_history {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (start : znth history 0 = (⟨U, graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧
      Advances X (znth history n) (znth history (SetTheory.succ n))) :
    letI := class_zf X
    let C := basePoint X
    ∃ f : ConstructiblePoint X, Seq f ∧ lh f = (ω : ConstructiblePoint X) ∧
      CanonicalCarrierDiagram (⋃ˢ C) C (⟨graph, w.proper⟩ : ConstructiblePoint X) f ∧
      ∀ n ∈ (ω : ConstructiblePoint X),
        Restricts X (kpair.π₁ (znth history n.val)) X X (znth f n).val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let lower := ⋃ˢ C
  obtain ⟨seeds, seedSeq, seedLen, seedFirst, reads⟩ := w.constructible_seed_history closed start each
  let value (n : Point) := carrierGraph lower C (znth seeds n)
  have defined : ℒₛₑₜ-function₁ value := by
    letI := carrierGraph_definable lower C
    exact DefinableFunction₁.comp (F := carrierGraph lower C)
      (DefinableFunction₂.comp (F := znth) (DefinableFunction.const seeds) (DefinableFunction.projection 0))
  let f := OpenTuring.SetTheory.Graphs.functionGraphOver (ω : Point) value defined
  have entry (n : Point) (hn : n ∈ (ω : Point)) : (⟨n, value n⟩ₖ : Point) ∈ f :=
    (OpenTuring.SetTheory.Graphs.functionGraphOver_apply _ _ _ _ _).mpr ⟨hn, rfl⟩
  have fn : f ∈ range f ^ (ω : Point) :=
    OpenTuring.SetTheory.Graphs.functionGraphOver_function _ _ _ _ fun n hn => mem_range_of_kpair_mem (entry n hn)
  have domain := domain_eq_of_mem_function fn
  have seq : Seq f := ⟨IsFunction.of_mem fn, ω, domain, inferInstance⟩
  have length := seq.lh_eq_of domain
  have canonical : CanonicalCarrierDiagram lower C (⟨graph, w.proper⟩ : Point) f :=
    ⟨seeds, seedSeq, seedLen, seedFirst, seq, length, fun n hn =>
      ⟨(reads n hn).2, seq.znth_eq_of_mem (entry n hn)⟩⟩
  refine ⟨f, seq, length, canonical, fun n hn => ?_⟩
  have ambient : n.val ∈ (ω : V) := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show n.val ∈ (ω : Point).val from hn)
  obtain ⟨_, _, state⟩ := (each n.val ambient).1
  have stateClosed : OpenTuring.SetTheory.Rank.SuccClosed state.heightOrdinal.toOrdinal :=
    (show state.heightOrdinal.toOrdinal = w.heightOrdinal.toOrdinal from Ordinal.ext rfl).symm ▸ closed
  let seed : Point := ⟨kpair.π₂ (znth history n.val), state.proper⟩
  have same : znth seeds n = seed := Subtype.ext (reads n hn).1
  rw [seq.znth_eq_of_mem (entry n hn)]
  change Restricts X (kpair.π₁ (znth history n.val)) X X (carrierGraph lower C (znth seeds n)).val
  rw [same]
  exact state.canonical_carrier_graph stateClosed

end OpenTuring.Theory.I0.Iteration
