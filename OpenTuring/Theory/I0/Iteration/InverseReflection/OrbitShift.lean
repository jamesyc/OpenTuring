module
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingReflectingCardinals
public import OpenTuring.Theory.I0.Iteration.FiniteIteration
public import OpenTuring.Theory.I0.Iteration.InverseReflection.PrefixChart
public import OpenTuring.Theory.I0.Iteration.Limit.LimitOrbitTransfer

public section


open OpenTuring.SetTheory.Recursion (seq_function_into)

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs
open OpenTuring.OmegaInterpretation (add succ_add add_succ)

open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary at_iff_mem_kpair)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A set orbit for the measure named by an iteration row. Its
requirements are first-order in that measure and its critical point. -/
@[expose] def OrbitTrace (height X U κ s : V) : Prop :=
  s ∈ X ∧ Seq s ∧ lh s = (ω : V) ∧ znth s 0 = κ ∧
  (∀ i ∈ (ω : V), znth s i ∈ height ∧ znth s i ∈ znth s (SetTheory.succ i) ∧
    MapAt X U (znth s i) (znth s (SetTheory.succ i))) ∧
  ∀ a ∈ height, ∃ i ∈ (ω : V), a ∈ znth s i

theorem shift_orbit_trace {height κ W X U graph q s : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (adv : Advances X (⟨U,graph⟩ₖ : V) q) (trace : OrbitTrace height X U κ s) :
    ∃ ν t, Witness height ν W X (kpair.π₁ q) (kpair.π₂ q) ∧ OrbitTrace height X (kpair.π₁ q) ν t ∧
      ∀ n ∈ (ω : V), znth t n = znth s (SetTheory.succ n) := by
  obtain ⟨ν,next,cAt,_⟩ := w.witness_of_advance closed adv
  let t := finiteTail s (1 : V)
  obtain ⟨sq,len⟩ := finite_tail_shape s (1 : V)
  have read (n : V) (hn : n ∈ (ω : V)) : znth t n = znth s (SetTheory.succ n) := by
    rw [show t = finiteTail s (1 : V) from rfl,finiteTail_at _ _ hn]
    change znth s (add (SetTheory.succ (0 : V)) n) = _
    rw [succ_add _ _ hn,OpenTuring.OmegaInterpretation.zero_add _ hn]
  have old (n : V) (hn : n ∈ (ω : V)) := trace.2.2.2.2.1 n hn
  have initial : znth s 1 = ν := by
    have e : MapAt X U κ (znth s 1) := (trace.2.2.2.1) ▸ (old 0 zero_mem_ω).2.2
    let k : ConstructiblePoint X := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
    exact (w.classMap_value k _ e).symm.trans (w.classMap_value k _ cAt)
  have inside : t ∈ X := by
    rw [w.carrier_eq_power_lower,mem_power_iff]
    intro x hx
    obtain ⟨i,_,a,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function (seq_function_into sq (subset_refl _)) _ hx)
    have iω : i ∈ (ω : V) := len ▸ sq.lt_lh_of_mem hx
    have value : a = znth s (SetTheory.succ i) := (sq.znth_eq_of_mem hx).symm.trans (read i iω)
    rw [w.lowerLevel]
    exact pair_at_limit w.heightOrdinal.toOrdinal closed (w.naturals_below_height i iω)
      (OpenTuring.SetTheory.Rank.ordinal_subset_level w.heightOrdinal.toOrdinal a
        (value.symm ▸ (old _ (ω_succ_closed iω)).1))
  refine ⟨ν,t,next,⟨inside,sq,len,(read 0 zero_mem_ω).trans initial,?_,?_⟩,read⟩
  · intro n hn
    have here := old n hn
    have further := old _ (ω_succ_closed hn)
    rw [read n hn,read _ (ω_succ_closed hn)]
    exact ⟨further.1,further.2.1,w.advance_commutes closed adv
      (OpenTuring.SetTheory.Classes.ordinal_in_class X (w.heightOrdinal.of_mem here.1).toOrdinal) here.2.2 further.2.2⟩
  · intro a h
    obtain ⟨n,hn,small⟩ := trace.2.2.2.2.2 a h
    refine ⟨n,hn,?_⟩
    rw [read n hn]
    exact (w.heightOrdinal.of_mem (old _ (ω_succ_closed hn)).1).toIsTransitive.transitive _ (old n hn).2.1 _ small

set_option maxHeartbeats 1200000 in
private theorem orbitTrace_definable (height X : V) : ℒₛₑₜ-relation₃[V] (OrbitTrace height X) := by
  have base : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => v 2 ∈ X ∧ Seq (v 2) ∧ lh (v 2) = (ω : V) ∧ znth (v 2) 0 = v 1) := by
    definability
  letI := mapAt_definable_with_measure X
  let step (U s n : V) := znth s n ∈ height ∧ znth s n ∈ znth s (SetTheory.succ n) ∧
    MapAt X U (znth s n) (znth s (SetTheory.succ n))
  have defStep : ℒₛₑₜ-relation₃[V] step := by unfold step; definability
  letI := defStep
  have steps : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => ∀ n ∈ (ω : V), step (v 0) (v 2) n) := by
    have inside : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => v 0 ∈ (ω : V)) := by definability
    exact Definable.all (Definable.imp inside (DefinableRel₃.comp (P := step)
      (DefinableFunction.projection 1) (DefinableFunction.projection 3) (DefinableFunction.projection 0)))
  let covers (a s : V) := ∃ n ∈ (ω : V), a ∈ znth s n
  have defCovers : ℒₛₑₜ-relation[V] covers := by unfold covers; definability
  letI := defCovers
  have cofinal : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => ∀ a ∈ height, covers a (v 2)) := by
    have inside : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => v 0 ∈ height) := by definability
    exact Definable.all (Definable.imp inside (DefinableRel.comp (P := covers)
      (DefinableFunction.projection 0) (DefinableFunction.projection 3)))
  have each := Definable.and base (Definable.and steps cofinal)
  exact each.of_iff fun _ => by simp only [OrbitTrace,step,covers,and_assoc]

set_option maxHeartbeats 500000 in
/-- Internally iterate the witness and the orbit tail together. This
raises the critical point above any requested ordinal below the common
height, including a point reached at a nonstandard time. -/
theorem raise_critical_along_orbit {height κ W X U graph s : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (trace : OrbitTrace height X U κ s)
    {b : V} (bH : b ∈ height) :
    ∃ ν μ g t, b ∈ ν ∧ Witness height ν W X μ g ∧ OrbitTrace height X μ ν t := by
  obtain ⟨history,_,_,start,each⟩ := w.iteration_history closed
  let fields (c row : V) := Witness height c W X (kpair.π₁ row) (kpair.π₂ row)
  let good (n : V) := ∃ c t,
    fields c (znth history n) ∧ OrbitTrace height X (kpair.π₁ (znth history n)) c t ∧
    ∀ i ∈ (ω : V), znth t i = znth s (add n i)
  letI : ℒₛₑₜ-relation[V] fields := iterationFields_definable height W X
  letI := orbitTrace_definable height X
  let shifted (n t : V) := ∀ i ∈ (ω : V), znth t i = znth s (add n i)
  have shifts : ℒₛₑₜ-relation[V] shifted := by unfold shifted; definability
  letI := shifts
  have defGood : ℒₛₑₜ-predicate[V] good := by
    have p : (ℒₛₑₜ).DefinableFunction (fun v : Fin 3 → V => znth history (v 2)) := by definability
    have m : (ℒₛₑₜ).DefinableFunction (fun v : Fin 3 → V => kpair.π₁ (znth history (v 2))) :=
      DefinableFunction₁.comp (F := kpair.π₁) p
    have f : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => fields (v 1) (znth history (v 2))) :=
      DefinableRel.comp (P := fields) (DefinableFunction.projection 1) p
    have t : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => OrbitTrace height X (kpair.π₁ (znth history (v 2))) (v 1) (v 0)) :=
      DefinableRel₃.comp (P := OrbitTrace height X) m (DefinableFunction.projection 1) (DefinableFunction.projection 0)
    have r : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => shifted (v 2) (v 0)) :=
      DefinableRel.comp (P := shifted) (DefinableFunction.projection 2) (DefinableFunction.projection 0)
    exact Definable.exs (Definable.exs (Definable.and f (Definable.and t r)))
  have all : ∀ n ∈ (ω : V), good n := by
    apply naturalNumber_induction good defGood
    · refine ⟨κ,s,?_,?_,fun n hn => ?_⟩
      · simpa only [fields,start,kpair.π₁_kpair,kpair.π₂_kpair] using w
      · simpa only [start,kpair.π₁_kpair] using trace
      · rw [OpenTuring.OmegaInterpretation.zero_add _ hn]
    · intro n hn ih
      obtain ⟨c,t,current,has,reads⟩ := ih
      have shape := (each n hn).1.1
      have adv : Advances X (⟨kpair.π₁ (znth history n),kpair.π₂ (znth history n)⟩ₖ : V)
          (znth history (SetTheory.succ n)) := by rw [← shape]; exact (each n hn).2
      have same : w.heightOrdinal.toOrdinal = current.heightOrdinal.toOrdinal := Ordinal.ext rfl
      obtain ⟨d,u,next,orbit,nextAt⟩ := shift_orbit_trace current (same ▸ closed) adv has
      refine ⟨d,u,next,orbit,fun i hi => ?_⟩
      rw [nextAt i hi,reads _ (ω_succ_closed hi),add_succ n i hi,succ_add n i hi]
  obtain ⟨n,hn,hit⟩ := trace.2.2.2.2.2 b bH
  obtain ⟨c,t,witness,orbit,reads⟩ := all n hn
  have eq : c = znth s n := by
    rw [← orbit.2.2.2.1,reads 0 zero_mem_ω,OpenTuring.OmegaInterpretation.add_zero]
  exact ⟨c,_,_,t,eq.symm ▸ hit,witness,orbit⟩

/-- Record the class orbit as ambient set data, so it can drive internal
induction together with the witness history. -/
theorem orbit_trace_of_class {height κ W X U graph : V} (w : Witness height κ W X U graph) :
    letI := class_zf X
    let P := ConstructiblePoint X
    let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
    ∀ s : P, s ∈ basePoint X → Seq s → lh s = (ω : P) →
      ClassOrbit H K s w.classMap → OrbitTrace height X U κ s.val := by
  letI := class_zf X
  let P := ConstructiblePoint X
  let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
  dsimp only
  intro s sIn seq len orbit
  have omega := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)
  let time (n : V) (hn : n ∈ (ω : V)) : P := ⟨n,class_mem (ω : P).property (omega.symm ▸ hn)⟩
  have timeIn (n : V) (hn : n ∈ (ω : V)) : time n hn ∈ (ω : P) := by
    change n ∈ (ω : P).val
    exact omega.symm ▸ hn
  have read (n : V) (hn : n ∈ (ω : V)) := class_znth_val s (time n hn)
  have bound (n : V) (hn : n ∈ (ω : V)) : znth s.val n ∈ height := by
    have h : (znth s (time n hn)).val ∈ height := orbit.stages (time n hn) (timeIn n hn)
    exact read n hn ▸ h
  have atStep (n : V) (hn : n ∈ (ω : V)) :
      MapAt X U (znth s.val n) (znth s.val (SetTheory.succ n)) := by
    let i := time n hn
    have e := w.classMap_at (znth s i)
    rw [orbit.shift i (timeIn n hn)] at e
    rw [class_znth_val s i,class_znth_val s (SetTheory.succ i),TransitiveClass.succ_val] at e
    exact e
  have start : znth s.val 0 = κ := by
    have eq := congrArg Subtype.val orbit.first
    rw [class_znth_val s (0 : P),show (0 : P).val = (0 : V) from TransitiveClass.empty_val] at eq
    exact eq
  have growth : ∀ n ∈ (ω : V), znth s.val n ∈ znth s.val (SetTheory.succ n) := by
    apply naturalNumber_induction (fun n => znth s.val n ∈ znth s.val (SetTheory.succ n)) (by definability)
    · have firstStep : MapAt X U κ (znth s.val (SetTheory.succ 0)) := start ▸ atStep 0 zero_mem_ω
      have e : (w.classMap K).val = znth s.val (SetTheory.succ 0) :=
        w.classMap_value K _ firstStep
      have rises : κ ∈ (w.classMap K).val := orbit.rises
      rw [e] at rises
      rwa [start]
    · intro n hn ih
      exact (w.map_mem_iff (OpenTuring.SetTheory.Classes.ordinal_in_class X (w.heightOrdinal.of_mem (bound n hn)).toOrdinal)
        (OpenTuring.SetTheory.Classes.ordinal_in_class X (w.heightOrdinal.of_mem (bound _ (ω_succ_closed hn))).toOrdinal)
        (atStep n hn) (atStep _ (ω_succ_closed hn))).mp ih
  refine ⟨sIn,(class_seq_iff s).mp seq,(class_lh_val s).symm.trans ((congrArg Subtype.val len).trans omega),start,
    fun n hn => ⟨bound n hn,growth n hn,atStep n hn⟩,?_⟩
  intro a ha
  let point : P := ⟨a,OpenTuring.SetTheory.Classes.ordinal_in_class X (w.heightOrdinal.of_mem ha).toOrdinal⟩
  obtain ⟨i,hi,atI⟩ := orbit.cofinal point ha
  have hiω : i.val ∈ (ω : V) := omega ▸ (show i.val ∈ (ω : P).val from hi)
  exact ⟨i.val,hiω,(class_znth_val s i) ▸ atI⟩

/-- The ambient trace of an iterate recovers the class orbit using the
proper witness's original set-coded restriction. -/
theorem class_orbit_of_trace {height κ W X U graph s : V} (w : Witness height κ W X U graph)
    (trace : OrbitTrace height X U κ s) :
    letI := class_zf X
    let P := ConstructiblePoint X
    let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
    let v : P := ⟨s,class_mem (base_in_class X) trace.1⟩
    Seq v ∧ lh v = (ω : P) ∧ ClassOrbit H K v w.classMap := by
  letI := class_zf X
  let P := ConstructiblePoint X
  let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
  let v : P := ⟨s,class_mem (base_in_class X) trace.1⟩
  let low := ⋃ˢ basePoint X
  let g : P := ⟨graph,w.proper⟩
  have hOrd := (TransitiveClass.ordinal_iff H).mpr w.heightOrdinal
  have kOrd := (TransitiveClass.ordinal_iff K).mpr w.criticalOrdinal
  have ωeq := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)
  have lowEq : cumulativeLevel H = low := w.source_orbit_levels.1
  have typed := w.source_orbit_seed.1
  have reads := w.source_orbit_seed.2
  have trW : IsTransitive W := w.lowerLevel.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal
  have lowAt : MapAt X U W W := by
    have law := w.classMap_at low
    rw [w.classMap_lower,w.lowerPoint_val] at law
    exact law
  have inClass : OpenTuring.SetTheory.Classes.RelativeConstructible X W := w.lowerPoint_val ▸ low.property
  obtain ⟨r,sub,coded,entries⟩ := w.restricts_fixed_transitive inClass trW lowAt
  have exactGraph : r = graph := by
    apply mem_ext_iff.mpr
    intro e
    constructor
    · intro hr
      obtain ⟨x,hx,y,_,rfl⟩ := mem_prod_iff.mp (sub _ hr)
      exact (w.restriction.map_iff hx).mp ((entries x hx y).mp ((at_iff_mem_kpair r x y).mpr hr))
    · intro hg
      obtain ⟨x,hx,y,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function w.restriction.1 _ hg)
      exact (at_iff_mem_kpair r x y).mp ((entries x hx y).mpr ((w.restriction.map_iff hx).mpr hg))
  have ambient : CodedElementary W graph := exactGraph ▸ coded
  have internalCode : CodedElementary low g := by
    apply class_codedElementary_of_ambient
    change CodedElementary low.val graph
    rw [w.lowerPoint_val]
    exact ambient
  have gfn : g ∈ cumulativeLevel H ^ cumulativeLevel H := lowEq.symm ▸ typed
  have val : ∀ x ∈ cumulativeLevel H, value g x = w.classMap x := lowEq.symm ▸ reads
  have fixes (x : P) (hx : x ∈ K) : w.classMap x = x := Subtype.ext (w.classMap_value x _ (w.fixesBelow _ hx))
  have upper : cumulativeLevel K ⊆ cumulativeLevel H :=
    cumulativeLevel_mono (show kOrd.toOrdinal ≤ hOrd.toOrdinal from le_of_lt w.below)
  have rankFix (x : P) (hx : x ∈ cumulativeLevel K) : w.classMap x = x :=
    (val x (upper x hx)).symm.trans (fixes_lower_rank w.classMap_elementary kOrd.toOrdinal upper val fixes x hx)
  have shift (i : P) (hi : i ∈ (ω : P)) : w.classMap (znth v i) = znth v (SetTheory.succ i) := by
    have time : i.val ∈ (ω : V) := ωeq ▸ (show i.val ∈ (ω : P).val from hi)
    have e : MapAt X U (znth v.val i.val) (znth v.val (SetTheory.succ i.val)) :=
      (trace.2.2.2.2.1 _ time).2.2
    rw [← class_znth_val v i,← TransitiveClass.succ_val i,← class_znth_val v (SetTheory.succ i)] at e
    exact Subtype.ext (w.classMap_value _ _ e)
  have zero : (0 : P).val = (0 : V) := TransitiveClass.empty_val
  have start : znth v (0 : P) = K := by
    apply Subtype.ext
    rw [class_znth_val v (0 : P),zero]
    exact trace.2.2.2.1
  have rise : K ∈ w.classMap K := by
    rw [← start,shift 0 zero_mem_ω]
    change (znth v (0 : P)).val ∈ (znth v (SetTheory.succ (0 : P))).val
    rw [class_znth_val,class_znth_val,TransitiveClass.succ_val,zero]
    exact (trace.2.2.2.2.1 0 zero_mem_ω).2.1
  refine ⟨(class_seq_iff v).mpr trace.2.1,Subtype.ext ((class_lh_val v).trans (trace.2.2.1.trans ωeq.symm)),
    hOrd,kOrd,w.below,rise,⟨g,gfn,lowEq.symm ▸ internalCode.2,val⟩,rankFix,Subtype.ext (w.classMap_value H _ w.fixesHeight),
    start,shift,?_,?_⟩
  · intro i hi
    change (znth v i).val ∈ height
    rw [class_znth_val]
    exact (trace.2.2.2.2.1 _ (ωeq ▸ (show i.val ∈ (ω : P).val from hi))).1
  · intro b hb
    obtain ⟨n,hn,hit⟩ := trace.2.2.2.2.2 b.val hb
    let i : P := ⟨n,class_mem (ω : P).property (ωeq.symm ▸ hn)⟩
    have hi : i ∈ (ω : P) := by
      change n ∈ (ω : P).val
      exact ωeq.symm ▸ hn
    refine ⟨i,hi,?_⟩
    change b.val ∈ (znth v i).val
    rw [class_znth_val]
    exact hit

end OpenTuring.Theory.I0.Iteration.InverseReflection
