module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingReflectingCardinals
public import OpenTuring.Theory.I0.Iteration.Limit.DiagonalLowerGraph

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines cumulativeLevel_mono)
open OpenTuring.SetTheory.Coding.SetAssignments (PreservesSatisfaction preservesSatisfaction_defines at_iff_mem_kpair)

open OpenTuring.SetTheory.Coding.FormulaWords (preservesSatisfactionDef)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def OrbitGraph (h k s g : V) : Prop :=
  IsOrdinal h ∧ IsOrdinal k ∧ k ∈ h ∧ k ∈ value g k ∧
  g ∈ cumulativeLevel h ^ cumulativeLevel h ∧ PreservesSatisfaction (cumulativeLevel h) (cumulativeLevel h) g ∧
  (∀ x ∈ cumulativeLevel k, value g x = x) ∧ znth s (0 : V) = k ∧
  (∀ n ∈ (ω : V), value g (znth s n) = znth s (succ n)) ∧ (∀ n ∈ (ω : V), znth s n ∈ h) ∧
  ∀ b ∈ h, ∃ n ∈ (ω : V), b ∈ znth s n

private def orbitGraphDef : SetTheorySemisentence 4 :=
  “h k s g. !IsOrdinal.dfn h ∧ !IsOrdinal.dfn k ∧ k ∈ h ∧ ∃ next D K z w,
    !value.dfn next g k ∧ k ∈ next ∧ !cumulativeLevelDef D h ∧ !cumulativeLevelDef K k ∧ !isEmpty z ∧ !isω w ∧
    !OpenTuring.SetTheory.Graphs.functionGraph g D D ∧ !preservesSatisfactionDef D D g ∧ (∀ x ∈ K, !value.dfn x g x) ∧ !znth.dfn k s z ∧
    (∀ n ∈ w, ∃ a m b, !znth.dfn a s n ∧ !succ.dfn m n ∧ !znth.dfn b s m ∧ !value.dfn b g a) ∧
    (∀ n ∈ w, ∃ a ∈ h, !znth.dfn a s n) ∧ ∀ b ∈ h, ∃ n ∈ w, ∃ a, !znth.dfn a s n ∧ b ∈ a”

private theorem orbitGraph_defines : ℒₛₑₜ-relation₄[V] OrbitGraph via orbitGraphDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  refine .mk fun v => ?_
  simp [orbitGraphDef,OrbitGraph,IsOrdinal.defined.iff,value.defined.iff,cumulativeLevel_defines.iff,
    OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,preservesSatisfaction_defines.iff,empty.iff,ω.defined.iff,znth.defined.iff,succ.defined.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,zero_def,eq_comm]

private theorem orbitGraph_iff {h k s g : V} {j : V → V} (rep : ∀ x ∈ cumulativeLevel h, value g x = j x)
    (fixed : j h = h) (typed : g ∈ cumulativeLevel h ^ cumulativeLevel h) :
    OrbitGraph h k s g ↔ ClassOrbit h k s j := by
  constructor
  · rintro ⟨ord,kord,below,rise,fn,elem,fix,first,shift,stages,cover⟩
    have low := OpenTuring.SetTheory.Rank.ordinal_subset_level ord.toOrdinal
    have sub := cumulativeLevel_mono (show kord.toOrdinal ≤ ord.toOrdinal from le_of_lt below)
    exact ⟨ord,kord,below,rep k (low k below) ▸ rise,⟨g,fn,elem,rep⟩,
      fun x hx => (rep x (sub x hx)).symm.trans (fix x hx),fixed,first,
      fun n hn => (rep _ (low _ (stages n hn))).symm.trans (shift n hn),stages,cover⟩
  · intro data
    have low := OpenTuring.SetTheory.Rank.ordinal_subset_level data.heightOrdinal.toOrdinal
    have sub := cumulativeLevel_mono (show data.criticalOrdinal.toOrdinal ≤ data.heightOrdinal.toOrdinal from le_of_lt data.below)
    obtain ⟨g',fn,el,read⟩ := data.lowerGraph
    have eq : g = g' := by
      apply function_ext typed fn
      intro x hx y _ edge
      letI := IsFunction.of_mem typed
      have same : value g' x = y := (read x hx).trans ((rep x hx).symm.trans (value_of_entry edge))
      exact same ▸ function_value_entry fn hx
    exact ⟨data.heightOrdinal,data.criticalOrdinal,data.below,(rep k (low k data.below)).symm ▸ data.rises,
      typed,eq.symm ▸ el,fun x hx => (rep x (sub x hx)).trans (data.fixed x hx),data.first,
      fun n hn => (rep _ (low _ (data.stages n hn))).trans (data.shift n hn),data.stages,data.cofinal⟩

/-- Transfer the critical orbit using a single formula about the lower
graph. Its quantifiers range over all of the target model's natural numbers. -/
theorem ClassOrbit.transport {N : Type} [SetStructure N] [Nonempty N] [N↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {h k s g : V} {j : V → V} (o : ClassOrbit h k s j) (f : V → N)
    (el : ∀ {n : Nat} (φ : Formula n) (v : Fin n → V), φ.eval (· ∈ ·) v ↔ φ.eval (· ∈ ·) (f ∘ v))
    {J : N → N} (fixed : J (f h) = f h)
    (fn : g ∈ cumulativeLevel h ^ cumulativeLevel h) (rep : ∀ x ∈ cumulativeLevel h, value g x = j x)
    (reads : ∀ x ∈ cumulativeLevel (f h), value (f g) x = J x) :
    ClassOrbit (f h) (f k) (f s) J := by
  let args : Fin 4 → V := ![h,k,s,g]
  have source := (orbitGraph_iff rep o.fixedHeight fn).mpr o
  have old := (orbitGraph_defines.iff args).mpr source
  have moved := (firstOrder_across f el orbitGraphDef args).mp old
  have target : OrbitGraph (f h) (f k) (f s) (f g) := (orbitGraph_defines.iff (f ∘ args)).mp moved
  exact (orbitGraph_iff reads fixed target.2.2.2.2.1).mp target

variable {height κ W X U g s square Y : V}
variable (w : Witness height κ W X U g) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (first : znth s 0 = (⟨U,g⟩ₖ : V))
variable (each : ∀ n ∈ (ω : V), IterationState height W X (znth s n) ∧ Advances X (znth s n) (znth s (succ n)))
variable (ident : ∀ x, AmbientCollapsed X s x ↔ OpenTuring.SetTheory.Classes.RelativeConstructible Y x)
local notation "A" => ConstructiblePoint X
local notation "B" => ConstructiblePoint Y

/-- Identify the two rank levels used by the source class orbit. -/
theorem Witness.source_orbit_levels [A↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    let h : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    cumulativeLevel h = ⋃ˢ basePoint X ∧ cumulativeLevel (succ h) = basePoint X := by
  let h : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let low := ⋃ˢ basePoint X
  have named : (⟨w.heightOrdinal.toOrdinal.succ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal.succ⟩ : A) = succ h :=
    Subtype.ext (TransitiveClass.succ_val h).symm
  have localLevel (a : Ordinal V) (le : a ≤ w.heightOrdinal.toOrdinal.succ) :
      (cumulativeLevel (⟨a,OpenTuring.SetTheory.Classes.ordinal_in_class X a⟩ : A)).val = cumulativeLevel a.val :=
    TransitiveClass.cumulativeLevel_val w.heightOrdinal.toOrdinal.succ
      (w.carrier ▸ (basePoint X).property) (OpenTuring.SetTheory.Classes.ordinal_in_class X) a le
  have lowEq : cumulativeLevel h = low := Subtype.ext
    ((localLevel w.heightOrdinal.toOrdinal w.heightOrdinal.toOrdinal.lt_succ.le).trans (w.lowerLevel.symm.trans w.lowerPoint_val.symm))
  have carrierEq : cumulativeLevel (succ h) = basePoint X := by
    rw [← named]
    exact Subtype.ext ((localLevel w.heightOrdinal.toOrdinal.succ le_rfl).trans w.carrier.symm)
  exact ⟨lowEq,carrierEq⟩

/-- The set-coded seed presents the class map on the lower rank level. -/
theorem Witness.source_orbit_seed [A↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    let low := ⋃ˢ basePoint X
    let seed : A := ⟨g,w.proper⟩
    seed ∈ low ^ low ∧ ∀ a ∈ low, value seed a = w.classMap a := by
  let low := ⋃ˢ basePoint X
  let seed : A := ⟨g,w.proper⟩
  have lowVal : low.val = W := w.lowerPoint_val
  have atLow : seed ∈ low ^ low := (class_function_iff seed low low).mpr (by
    change g ∈ low.val ^ low.val
    rw [lowVal]
    exact w.restriction.1)
  refine ⟨atLow,?_⟩
  intro a ha
  have here : a.val ∈ low.val := ha
  have inside : a.val ∈ W := lowVal ▸ here
  have hit := (w.restriction.map_iff inside).mp (w.classMap_at a)
  letI := IsFunction.of_mem atLow
  have old : OpenTuring.SetTheory.Coding.AssignmentCode.At (fun u v : V => u ∈ v) g a.val (w.classMap a).val := (at_iff_mem_kpair _ _ _).mpr hit
  have inner := (class_at_iff seed a (w.classMap a)).mpr old
  exact value_of_entry (f := seed) ((at_iff_mem_kpair seed a (w.classMap a)).mp inner)

private theorem transport_rank_parameters {N : Type} [SetStructure N] [Nonempty N] [N↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (f : V → N) (elem : ∀ {n : Nat} (φ : Formula n) (e : Fin n → V),
      φ.eval (· ∈ ·) e ↔ φ.eval (· ∈ ·) (f ∘ e)) {h low seed v : V}
    (lowEq : cumulativeLevel h = low) (atLow : seed ∈ low ^ low) (sq : Seq v) :
    f low = cumulativeLevel (f h) ∧ f (cumulativeLevel (succ h)) = cumulativeLevel (succ (f h)) ∧
    f seed ∈ (f low) ^ (f low) ∧ Seq (f v) := by
  have mapped (a : V) : f (cumulativeLevel a) = cumulativeLevel (f a) := by
    let args : Fin 2 → V := ![cumulativeLevel a,a]
    exact (cumulativeLevel_defines.iff (f ∘ args)).mp
      ((firstOrder_across f elem cumulativeLevelDef args).mp ((cumulativeLevel_defines.iff args).mpr rfl))
  have fs (a : V) : f (succ a) = succ (f a) := by
    let args : Fin 2 → V := ![succ a,a]
    exact (succ.defined.iff (f ∘ args)).mp ((firstOrder_across f elem succ.dfn args).mp ((succ.defined.iff args).mpr rfl))
  have typed : f seed ∈ (f low) ^ (f low) := by
    let args : Fin 3 → V := ![seed,low,low]
    exact (OpenTuring.SetTheory.Graphs.functionGraph_defines.iff (f ∘ args)).mp
      ((firstOrder_across f elem OpenTuring.SetTheory.Graphs.functionGraph args).mp ((OpenTuring.SetTheory.Graphs.functionGraph_defines.iff args).mpr atLow))
  let args : Fin 1 → V := ![v]
  have targetSeq : Seq (f v) := (seq.defined.iff (f ∘ args)).mp
    ((firstOrder_across f elem seq.dfn args).mp ((seq.defined.iff args).mpr sq))
  exact ⟨(congrArg f lowEq.symm).trans (mapped h),(mapped (succ h)).trans (congrArg cumulativeLevel (fs h)),typed,targetSeq⟩

include w closed clock pairs onto first each ident in
theorem Witness.diagonal_has_orbit [A↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [B↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (carrier : LimitValueAt X s 0 X Y) (tr : IsTransitive Y) (J : B → B)
    (acts : ∀ x z, DiagonalAt X s x.val z ↔ z = (J x).val)
    (v : A) (sq : Seq v)
    (source : ClassOrbit (⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩ : A)
      (⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩ : A) v w.classMap) :
    ∃ h k u : B, ClassOrbit h k u J ∧ Seq u ∧ basePoint Y = cumulativeLevel (succ h) := by
  obtain ⟨f,legs,elem⟩ := w.constructible_limit_leg closed clock pairs onto each ident zero_mem_ω
  let h : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let k : A := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
  let seed : A := ⟨g,w.proper⟩
  let low := ⋃ˢ basePoint X
  obtain ⟨lowEq,carrierEq⟩ := w.source_orbit_levels
  obtain ⟨atLow,atSeed⟩ := w.source_orbit_seed
  have rep (a : A) (ha : a ∈ cumulativeLevel h) : value seed a = w.classMap a := atSeed a (lowEq ▸ ha)
  obtain ⟨lower,next,typed,targetSeq⟩ := transport_rank_parameters f elem lowEq atLow sq
  have present : f (basePoint X) = basePoint Y := Subtype.ext ((legs (basePoint X) Y).mp carrier).symm
  have fixed : J (f h) = f h := by
    apply Subtype.ext
    exact ((acts (f h) (f h).val).mp ⟨0,zero_mem_ω,h.val,h.val,(legs h _).mpr rfl,
      by simpa only [first,kpair.π₁_kpair] using w.fixesHeight,(legs h _).mpr rfl⟩).symm
  have reads (x : B) (hx : x ∈ cumulativeLevel (f h)) : value (f seed) x = J x := by
    letI := IsFunction.of_mem typed
    have atX := w.diagonal_reads_limit_seed closed clock pairs onto first each ident carrier tr f legs elem J acts x (lower.symm ▸ hx)
    exact value_of_entry ((at_iff_mem_kpair _ _ _).mp atX)
  exact ⟨f h,f k,f v,ClassOrbit.transport (h := h) (k := k) (s := v) (g := seed) (j := w.classMap) (J := J) source f elem fixed (lowEq.symm ▸ atLow) rep reads,targetSeq,
    present.symm.trans ((congrArg f carrierEq.symm).trans next)⟩

end OpenTuring.Theory.I0.Iteration
