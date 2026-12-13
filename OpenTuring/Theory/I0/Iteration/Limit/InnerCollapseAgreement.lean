module
public import OpenTuring.Theory.I0.Iteration.Limit.InnerLimitValues

public section

open OpenTuring.SetTheory.Classes (class_mem relativeConstructibleStage stage_in_class)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Collapse
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun a b : V => a ∈ b)

section Iteration
variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (start : znth history 0 = (⟨U,graph⟩ₖ : V))
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto start each

/-- If the codes in an inner set cover a predecessor-closed ambient
family, the membership recursion on that set computes every value in
the family correctly. Extra codes in the inner set are allowed. -/
theorem Witness.inner_evaluation_agrees {A vals h : V}
    (down : ∀ p ∈ A, ∀ q, AmbientLimitNode X history q → AmbientCompare E X history q p → q ∈ A)
    (collapse : MostowskiCollapse A (AmbientCompare E X history) vals h)
    (B g : ConstructiblePoint X) (covers : ∀ p ∈ A, ∃ b ∈ B.val, TraceCorresponds X history graph b p) :
    letI := class_zf X
    TraceEvaluation (basePoint X) (⟨graph,w.proper⟩ : ConstructiblePoint X) B g →
    ∀ p ∈ A, ∀ z, (⟨p,z⟩ₖ : V) ∈ h → ∀ c ∈ B.val, TraceCorresponds X history graph c p → (⟨c,z⟩ₖ : V) ∈ g.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let seed : Point := ⟨graph,w.proper⟩
  intro evaluated
  have fn : g ∈ range g ^ B := by
    letI := evaluated.1.function
    simpa only [evaluated.2] using IsFunction.mem_function g
  have raw := (class_function_iff g B (range g)).mp fn
  letI := IsFunction.of_mem raw
  let fail (z : V) := ∃ p ∈ A, (⟨p,z⟩ₖ : V) ∈ h ∧ ∃ c ∈ B.val, TraceCorresponds X history graph c p ∧ (⟨c,z⟩ₖ : V) ∉ g.val
  have defined : ℒₛₑₜ-predicate[V] fail := by
    have relation := traceCorresponds_definable X history graph
    unfold fail
    definability
  let bad := sep vals fail defined
  have badMem {z : V} : z ∈ bad ↔ z ∈ vals ∧ fail z := mem_sep_iff
  intro p hp z entry c hc atC
  by_contra mismatch
  letI : IsNonempty bad := ⟨z,badMem.mpr ⟨(mem_of_mem_functions collapse.function entry).2,p,hp,entry,c,hc,atC,mismatch⟩⟩
  obtain ⟨z,hz,minimum⟩ := SetTheory.foundation bad
  obtain ⟨_,p,hp,entry,c,hc,atC,wrong⟩ := badMem.mp hz
  have earlier {u q b : V} (uz : u ∈ z) (qa : q ∈ A) (atU : (⟨q,u⟩ₖ : V) ∈ h)
      (bb : b ∈ B.val) (rep : TraceCorresponds X history graph b q) : (⟨b,u⟩ₖ : V) ∈ g.val := by
    by_contra missing
    exact minimum u (badMem.mpr ⟨(mem_of_mem_functions collapse.function atU).2,q,qa,atU,b,bb,rep,missing⟩) uz
  let a : Point := ⟨c,class_mem B.property hc⟩
  obtain ⟨v,_,readV⟩ := exists_of_mem_function fn a hc
  have actualV := (class_entry_iff g a v).mp readV
  have equal : v.val = z := by
    apply mem_ext_iff.mpr
    intro u
    constructor
    · intro uv
      let t : Point := ⟨u,class_mem v.property uv⟩
      obtain ⟨b,hb,edge,atT⟩ := (evaluated.1.equation a v readV t).mp uv
      obtain ⟨q,r,atB,atR,below⟩ := (w.correspondence_membership closed clock pairs onto start each b a).mp edge
      have rp := w.correspondence_unique closed clock pairs onto each atR atC
      subst r
      have qa := down p hp q atB.node below
      obtain ⟨s,_,atS⟩ := exists_of_mem_function collapse.function q qa
      have sz := (collapse.reflects q p s z atS entry).2.mp below
      have same : u = s := IsFunction.unique ((class_entry_iff g b t).mp atT) (earlier sz qa atS hb atB)
      exact same.symm ▸ sz
    · intro uz
      have zIn := (mem_of_mem_functions collapse.function entry).2
      have uIn := collapse.transitive.transitive z zIn u uz
      obtain ⟨q,atU⟩ := mem_range_iff.mp (collapse.onto.symm ▸ uIn)
      have qa := (mem_of_mem_functions collapse.function atU).1
      obtain ⟨b,hb,atB⟩ := covers q qa
      have atBVal := earlier uz qa atU hb atB
      let b' : Point := ⟨b,class_mem B.property hb⟩
      let t : Point := ⟨u,class_mem (range g).property (mem_of_mem_functions raw atBVal).2⟩
      have edge := (collapse.reflects q p u z atU entry).2.mpr uz
      exact (evaluated.1.equation a v readV t).mpr ⟨b',hb,
        (w.correspondence_membership closed clock pairs onto start each b' a).mpr ⟨q,p,atB,atC,edge⟩,
        (class_entry_iff g b' t).mpr atBVal⟩
  exact wrong (equal ▸ actualV)

/-- The actual collapsed value is constructible and is computed internally
as the eventual value of membership recursion on sets of trace codes. -/
theorem Witness.inner_collapse_value {p z : V} (c : ConstructiblePoint X)
    (rep : TraceCorresponds X history graph c.val p) (atZ : AmbientCollapseAt X history p z) :
    letI := class_zf X
    ∃ v : ConstructiblePoint X, v.val = z ∧ InnerLimitValue (basePoint X) (⟨graph,w.proper⟩ : ConstructiblePoint X) c v := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let seed : Point := ⟨graph,w.proper⟩
  obtain ⟨A,vals,h,nodes,down,collapse,entry⟩ := atZ
  have pIn := (mem_of_mem_functions collapse.function entry).1
  obtain ⟨β,bounds⟩ := w.bound_trace_representatives closed clock pairs onto start each nodes
  let stage : Point := ⟨relativeConstructibleStage X β.val,stage_in_class X β⟩
  let B := insert c stage
  have cIn : c ∈ B := mem_insert.mpr (.inl rfl)
  let R := InnerHullCompare (fun a b : Point => a ∈ b) C seed
  have relation : ℒₛₑₜ-relation[Point] R := by
    have member : ℒₛₑₜ-relation[Point] (fun a b : Point => a ∈ b) via “x y. x ∈ y” := .mk fun v => by simp
    letI := (innerHullCompare_defines member).to_definable
    exact DefinableRel₄.comp (P := InnerHullCompare (fun a b : Point => a ∈ b))
      (DefinableFunction.const C) (DefinableFunction.const seed) (DefinableFunction.projection 0) (DefinableFunction.projection 1)
  have computes (T : Point) (sub : B ⊆ T) : ∃ g : Point, TraceEvaluation C seed T g ∧ (⟨c.val,z⟩ₖ : V) ∈ g.val := by
    obtain ⟨g,attempt,dom⟩ := collapse_attempt_exists T R relation
      (w.inner_trace_set_wellFounded closed clock pairs onto start each T)
    have valid : TraceEvaluation C seed T g := ⟨attempt,dom⟩
    have covers (q : V) (hq : q ∈ A) : ∃ b ∈ T.val, TraceCorresponds X history graph b q := by
      obtain ⟨b,hb,hit⟩ := bounds q hq
      let b' : Point := ⟨b,class_mem stage.property hb⟩
      exact ⟨b,sub b' (mem_insert.mpr (.inr hb)),hit⟩
    exact ⟨g,valid,w.inner_evaluation_agrees closed clock pairs onto start each down collapse T g covers valid
      p pIn z entry c.val (sub c cIn) rep⟩
  obtain ⟨g,_,hit⟩ := computes B (subset_refl _)
  let v : Point := ⟨z, graph_value_in_class g ((at_iff_mem_kpair _ _ _).mpr hit)⟩
  refine ⟨v,rfl,B,cIn,fun T sub => ?_⟩
  obtain ⟨f,hf,edge⟩ := computes T sub
  exact ⟨f,hf,(class_entry_iff f c v).mpr edge⟩

/-- On valid codes the internal definition computes exactly the transitive
ambient collapse. -/
theorem Witness.inner_value_iff {p : V} (c v : ConstructiblePoint X)
    (rep : TraceCorresponds X history graph c.val p) :
    letI := class_zf X
    InnerLimitValue (basePoint X) (⟨graph,w.proper⟩ : ConstructiblePoint X) c v ↔ AmbientCollapseAt X history p v.val := by
  letI := class_zf X
  obtain ⟨z,atZ,unique⟩ := w.ambient_collapseAt_exists_unique closed clock pairs onto (fun k hk => (each k hk).1)
    (w.ambient_limit_wellFounded closed clock pairs onto each) rep.node
  obtain ⟨x,eq,computed⟩ := w.inner_collapse_value closed clock pairs onto start each c rep atZ
  constructor
  · intro internal
    have same := innerLimitValue_unique internal computed (w.inner_trace_set_wellFounded closed clock pairs onto start each)
    exact ((congrArg Subtype.val same).trans eq).symm ▸ atZ
  · intro external
    have same : v = x := Subtype.ext ((unique v.val external).trans eq.symm)
    exact same.symm ▸ computed

end Iteration
end OpenTuring.Theory.I0.Iteration
