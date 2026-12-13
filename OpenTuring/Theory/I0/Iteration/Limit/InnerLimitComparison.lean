module
public import OpenTuring.Theory.I0.Iteration.Limit.AmbientTailRuns
public import OpenTuring.Theory.I0.Iteration.Limit.InnerHullTrace
public import OpenTuring.Theory.I0.Iteration.Hulls.OrdinalHullCover
public import OpenTuring.Theory.I0.Iteration.Limit.StableTailDiagram

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (start : znth history 0 = (⟨U,graph⟩ₖ : V))
variable (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧
  Advances X (znth history n) (znth history (SetTheory.succ n)))

include w closed clock pairs onto start each

/-- Every trace admitted by the inner model eventually represents a
single point of the ambient direct limit. -/
theorem Witness.inner_trace_represents (code trace : ConstructiblePoint X) :
    letI := class_zf X
    InnerHullTrace (basePoint X) (⟨graph,w.proper⟩ : ConstructiblePoint X) code trace →
      ∃ p, AmbientLimitNode X history p ∧ ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n →
        AmbientLimitAt X history (⟨n,znth trace.val n⟩ₖ : V) p := by
  letI := class_zf X
  intro record
  obtain ⟨a,s,n,x,maps,_,ordinal,support,hn,_,diagram,functions,run⟩ := record
  let C := basePoint X
  let H := definableHull (insert s (insert C C)) (relativeConstructibleStage C a)
  obtain ⟨cut, bound, exactAfter⟩ := w.ordinal_hull_diagram_eventually_exact closed clock pairs onto start each
    a s maps ordinal support.1 support.2.1 support.2.2 diagram
  have time : n.val ∈ (ω : V) := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show n.val ∈ (ω : ConstructiblePoint X).val from hn)
  exact w.tail_run_represents closed clock pairs onto (fun k hk => (each k hk).1)
    (run.ambient_of_tail functions) time bound H.property exactAfter

/-- Any common fixed ordinal-supported hull containing the point gives
a trace for its specified ambient representative. -/
theorem Witness.trace_at_fixed_hull {p : V} (a s t x : ConstructiblePoint X) :
    letI := class_zf X
    let C := basePoint X
    IsOrdinal a → OrdinalSupport s → FixedByIteration X history a.val → FixedByIteration X history s.val →
    t ∈ (ω : ConstructiblePoint X) → x ∈ definableHull (insert s (insert C C)) (relativeConstructibleStage C a) →
    AmbientLimitAt X history (⟨t.val,x.val⟩ₖ : V) p →
    ∃ trace : ConstructiblePoint X, InnerHullTrace C (⟨graph,w.proper⟩ : ConstructiblePoint X)
      (⟨⟨a,s⟩ₖ,⟨t,x⟩ₖ⟩ₖ : ConstructiblePoint X) trace ∧
      ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n → AmbientLimitAt X history (⟨n,znth trace.val n⟩ₖ : V) p := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let states := fun n hn => (each n hn).1
  dsimp only
  intro ordinal support fa fs inside hx atPoint
  have time := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show t.val ∈ (ω : Point).val from inside)
  let H := definableHull (insert s (insert C C)) (relativeConstructibleStage C a)
  obtain ⟨maps,diagram,system,reads⟩ := w.constructible_fixed_hull_diagram closed start each a s fa fs
  obtain ⟨trace,run⟩ := carrierRun_exists (maps := maps) (start := t) (X := H) hx system.function
  have raw := run.ambient_of_tail (fun n hn _ => system.function n hn)
  have exactAt (n : V) (hn : n ∈ (ω : V)) (_ : t.val ⊆ n) :
      Restricts X (kpair.π₁ (znth history n)) H.val H.val (znth maps.val n) := by
    have inClass : n ∈ (ω : Point).val := ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)).symm ▸ hn
    let m : Point := ⟨n,class_mem (ω : Point).property inClass⟩
    obtain ⟨_, state⟩ := (states n hn).2
    have restr := state.restriction_of_inner_reads H (znth maps m) (system.function m inClass) (reads m inClass)
    simpa only [class_znth_val] using restr
  let code : Point := ⟨⟨a,s⟩ₖ,⟨t,x⟩ₖ⟩ₖ
  have coded : InnerHullTrace C (⟨graph,w.proper⟩ : Point) code trace :=
    ⟨a,s,t,x,maps,rfl,ordinal,support,inside,hx,diagram,
      fun n hn _ => system.function n hn,run⟩
  have initial : AmbientLimitAt X history (⟨t.val,znth trace.val t.val⟩ₖ : V) p := by
    rwa [raw.at_start time]
  exact ⟨trace,coded,t.val,time,w.tail_run_at closed clock pairs onto states raw H.property exactAt
    time (subset_refl _) (subset_refl _) initial⟩

/-- Every ambient limit point admits a representative computed in the
constructible model, with a common fixed ordinal support. -/
theorem Witness.inner_trace_onto {p : V} (node : AmbientLimitNode X history p) :
    letI := class_zf X
    ∃ code trace : ConstructiblePoint X,
      InnerHullTrace (basePoint X) (⟨graph,w.proper⟩ : ConstructiblePoint X) code trace ∧
      ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n → AmbientLimitAt X history (⟨n,znth trace.val n⟩ₖ : V) p := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let states := fun n hn => (each n hn).1
  obtain ⟨shape, time, belongs⟩ := node.1
  let x : Point := ⟨kpair.π₂ p, belongs⟩
  have inside : kpair.π₁ p ∈ (ω : Point).val := ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)).symm ▸ time
  let t : Point := ⟨kpair.π₁ p, class_mem (ω : Point).property inside⟩
  obtain ⟨δ,s,fa,seq,finite,ordinals,fs,hx⟩ := w.fixed_ordinal_hulls_cover closed clock pairs onto states x
  let a : Point := ⟨δ,OpenTuring.SetTheory.Classes.ordinal_in_class X δ⟩
  have atPoint := (congrArg (fun q : V => AmbientLimitAt X history q p) shape).mp
    (w.ambient_limit_reads_self closed clock pairs onto states node)
  exact ⟨_,w.trace_at_fixed_hull closed clock pairs onto start each a s t x ((TransitiveClass.ordinal_iff a).mpr δ.ordinal)
    ⟨seq,finite,ordinals⟩ fa.2 fs inside hx atPoint⟩

omit start in
/-- Both models read equality and membership from the same late
values, independently of the two chosen hulls. -/
theorem Witness.inner_limit_comparison (code other trace next : ConstructiblePoint X) (p q : V) :
    letI := class_zf X
    let C := basePoint X
    let seed : ConstructiblePoint X := ⟨graph,w.proper⟩
    InnerHullTrace C seed code trace → InnerHullTrace C seed other next →
    (∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n → AmbientLimitAt X history (⟨n,znth trace.val n⟩ₖ : V) p) →
    (∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n → AmbientLimitAt X history (⟨n,znth next.val n⟩ₖ : V) q) →
    (InnerHullCompare Eq C seed code other ↔ AmbientCompare Eq X history p q) ∧
    (InnerHullCompare (fun a b => a ∈ b) C seed code other ↔ AmbientCompare (fun a b => a ∈ b) X history p q) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  dsimp only
  intro first second left right
  have agreement := w.ambient_tail_compare closed clock pairs onto (fun n hn => (each n hn).1) left right
  have equality := tailValueCompare_iff_ambient (R := Eq) (E := Eq) (fun _ _ : Point => Subtype.ext_iff) trace next
  have membership := tailValueCompare_iff_ambient (R := fun a b : Point => a ∈ b)
    (E := fun a b : V => a ∈ b) (fun _ _ => Iff.rfl) trace next
  exact ⟨(inner_hull_compare_iff first second).trans (equality.trans agreement.1.symm),
    (inner_hull_compare_iff first second).trans (membership.trans agreement.2.symm)⟩

omit start in
/-- A tail cannot read two distinct ambient limit points. -/
theorem Witness.inner_trace_representative_unique (f p q : V)
    (left : ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n → AmbientLimitAt X history (⟨n,znth f n⟩ₖ : V) p)
    (right : ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n → AmbientLimitAt X history (⟨n,znth f n⟩ₖ : V) q) : p = q := by
  obtain ⟨c,hc,l⟩ := left
  obtain ⟨d,hd,r⟩ := right
  obtain ⟨m,hm,cm,dm⟩ := common_time hc hd
  have atP := l m hm cm
  exact (w.ambient_limit_at_unique closed clock pairs onto (fun n hn => (each n hn).1) atP.2.nodes.1).unique atP (r m hm dm)

end OpenTuring.Theory.I0.Iteration
