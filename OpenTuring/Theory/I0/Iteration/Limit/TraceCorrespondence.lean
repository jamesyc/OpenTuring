module
public import OpenTuring.Theory.I0.Iteration.Limit.InnerLimitComparison

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible relativeConstructible_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_set_stage class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.FirstOrder.MembershipFragment

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def traceFormula (X : V) : SetTheorySemiformula V 4 :=
  TransitiveClass.relativize (RelativeConstructible X) (lower innerHullTraceDef id Empty.elim)

private theorem traceFormula_eval {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (s c t : ConstructiblePoint X) :
    (traceFormula X).Eval ![X,s.val,c.val,t.val] id ↔ InnerHullTrace (basePoint X) s c t := by
  let v := ![basePoint X,s,c,t]
  have env : (fun i : Fin 4 => (v i).val) = ![X,s.val,c.val,t.val] := by
    funext i
    fin_cases i <;> rfl
  have classRead := TransitiveClass.relativize_eval (P := RelativeConstructible X) (lower innerHullTraceDef id Empty.elim) v
  rw [env] at classRead
  have reading : (lower innerHullTraceDef id Empty.elim).eval (· ∈ ·) v ↔ innerHullTraceDef.Evalb v := by
    simpa only [Semiformula.Evalb.eq_1, Function.comp_id, Empty.eq_elim] using lower_eval innerHullTraceDef id Empty.elim v
  exact classRead.trans (reading.trans (innerHullTrace_defines.iff v))

/-- The external graph of the comparison allows Collection to bound
constructible representatives of a set of ambient limit points. -/
def TraceCorresponds (X history seed code p : V) : Prop :=
  RelativeConstructible X code ∧ ∃ trace, RelativeConstructible X trace ∧
    (traceFormula X).Eval ![X,seed,code,trace] id ∧
    ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n → AmbientLimitAt X history (⟨n,znth trace n⟩ₖ : V) p

theorem TraceCorresponds.node {X history seed code p : V} (h : TraceCorresponds X history seed code p) :
    AmbientLimitNode X history p := by
  obtain ⟨_,_,_,_,n,hn,reads⟩ := h
  exact (reads n hn (subset_refl n)).1

theorem traceCorresponds_definable (X history seed : V) :
    ℒₛₑₜ-relation[V] (TraceCorresponds X history seed) := by
  let slots : Fin 4 → SetTheorySemiterm V 2 := ![&X,&seed,#0,#1]
  have traceDef : ℒₛₑₜ-relation[V] (fun c t => (traceFormula X).Eval ![X,seed,c,t] id) := by
    refine ⟨(Rew.subst slots) ▹ traceFormula X, fun v => ?_⟩
    rw [Semiformula.eval_substs]
    have env : Semiterm.val v id ∘ slots = ![X,seed,v 0,v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [env]
  letI := (relativeConstructible_defines (V := V)).to_definable
  letI := (ambientLimitAt_defines (V := V)).to_definable
  have traceArgs : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => (traceFormula X).Eval ![X,seed,v 1,v 0] id) :=
    traceDef.retraction ![1,0]
  unfold TraceCorresponds
  definability

theorem traceCorresponds_iff {X history : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (seed code : ConstructiblePoint X) (p : V) :
    TraceCorresponds X history seed.val code.val p ↔ ∃ t : ConstructiblePoint X, InnerHullTrace (basePoint X) seed code t ∧
      ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n → AmbientLimitAt X history (⟨n,znth t.val n⟩ₖ : V) p := by
  constructor
  · rintro ⟨_,t,known,trace,reads⟩
    let f : ConstructiblePoint X := ⟨t,known⟩
    exact ⟨f,(traceFormula_eval seed code f).mp trace,reads⟩
  · rintro ⟨t,trace,reads⟩
    exact ⟨code.property,t.val,t.property,(traceFormula_eval seed code t).mpr trace,reads⟩

section Comparison

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (start : znth history 0 = (⟨U,graph⟩ₖ : V))
variable (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧ Advances X (znth history n) (znth history (SetTheory.succ n)))

include w closed clock pairs onto start each

omit start in
theorem Witness.correspondence_unique {c p q : V} (one : TraceCorresponds X history graph c p)
    (two : TraceCorresponds X history graph c q) : p = q := by
  letI := class_zf X
  let seed : ConstructiblePoint X := ⟨graph,w.proper⟩
  let code : ConstructiblePoint X := ⟨c,one.1⟩
  obtain ⟨f, first, left⟩ := (traceCorresponds_iff seed code p).mp one
  obtain ⟨g, second, right⟩ := (traceCorresponds_iff seed code q).mp two
  have eq := inner_hull_trace_unique first second
  subst g
  exact w.inner_trace_representative_unique closed clock pairs onto each f.val p q left right

theorem Witness.correspondence_membership (a b : ConstructiblePoint X) :
    letI := class_zf X
    InnerHullCompare (fun x y => x ∈ y) (basePoint X) (⟨graph,w.proper⟩ : ConstructiblePoint X) a b ↔
      ∃ p q, TraceCorresponds X history graph a.val p ∧ TraceCorresponds X history graph b.val q ∧
        AmbientCompare (fun x y : V => x ∈ y) X history p q := by
  letI := class_zf X
  let seed : ConstructiblePoint X := ⟨graph,w.proper⟩
  constructor
  · rintro h
    obtain ⟨f,g,first,second,comp⟩ := h
    obtain ⟨p,_,left⟩ := w.inner_trace_represents closed clock pairs onto start each a f first
    obtain ⟨q,_,right⟩ := w.inner_trace_represents closed clock pairs onto start each b g second
    exact ⟨p,q,(traceCorresponds_iff seed a p).mpr ⟨f,first,left⟩,(traceCorresponds_iff seed b q).mpr ⟨g,second,right⟩,
      ((w.inner_limit_comparison closed clock pairs onto each a b f g p q first second left right).2).mp
        ⟨f,g,first,second,comp⟩⟩
  · rintro ⟨p,q,ap,bq,edge⟩
    obtain ⟨f,first,left⟩ := (traceCorresponds_iff seed a p).mp ap
    obtain ⟨g,second,right⟩ := (traceCorresponds_iff seed b q).mp bq
    exact ((w.inner_limit_comparison closed clock pairs onto each a b f g p q first second left right).2).mpr edge

end Comparison

/-- One constructible stage suffices for a set of ambient representatives,
even if that set itself lies outside the constructible class. -/
theorem Witness.bound_trace_representatives {height κ W X U graph history square A : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (start : znth history 0 = (⟨U,graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧ Advances X (znth history n) (znth history (SetTheory.succ n)))
    (nodes : ∀ p ∈ A, AmbientLimitNode X history p) :
    ∃ β : Ordinal V, ∀ p ∈ A, ∃ c ∈ OpenTuring.SetTheory.Classes.relativeConstructibleStage X β.val, TraceCorresponds X history graph c p := by
  letI := class_zf X
  let seed : ConstructiblePoint X := ⟨graph,w.proper⟩
  let representsCode (p c : V) := TraceCorresponds X history graph c p
  have rel : ℒₛₑₜ-relation[V] representsCode := (traceCorresponds_definable X history graph).retraction ![1,0]
  obtain ⟨pool, collect⟩ := OpenTuring.SetTheory.Rank.boundedCollection_of_zf representsCode rel A
  have present : ℒₛₑₜ-predicate[V] (RelativeConstructible X) :=
    letI := (relativeConstructible_defines (V := V)).to_definable
    DefinableRel.comp (P := RelativeConstructible) (DefinableFunction.const X) (DefinableFunction.projection 0)
  let codes := sep pool (RelativeConstructible X) present
  have codeIn {c : V} : c ∈ codes ↔ c ∈ pool ∧ RelativeConstructible X c := mem_sep_iff
  obtain ⟨β, bound⟩ := class_set_stage (X := X) (A := codes) (fun _ h => (codeIn.mp h).2)
  refine ⟨β, fun p hp => ?_⟩
  obtain ⟨c,t,trace,tail⟩ := w.inner_trace_onto closed clock pairs onto start each (nodes p hp)
  have existsCode : ∃ c, representsCode p c := ⟨c.val,(traceCorresponds_iff seed c p).mpr ⟨t,trace,tail⟩⟩
  obtain ⟨d, inside, hit⟩ := collect p hp existsCode
  exact ⟨d,bound d (codeIn.mpr ⟨inside,hit.1⟩),hit⟩

end OpenTuring.Theory.I0.Iteration
