module
public import OpenTuring.Theory.I0.Iteration.Limit.InnerTraceFoundation
public import OpenTuring.Theory.I0.Iteration.Limit.TraceCorrespondence

public section

open OpenTuring.SetTheory.Classes (class_mem relativeConstructibleStage stage_in_class)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun a b : V => a ∈ b)

@[expose] def AmbientBadPoint (X history p : V) : Prop :=
  ∃ A : V, p ∈ A ∧ (∀ q ∈ A, AmbientLimitNode X history q) ∧
    ∀ q ∈ A, ∃ r ∈ A, AmbientCompare E X history r q

@[expose] def InnerBadPoint (C seed c : V) : Prop :=
  ∃ A : V, c ∈ A ∧ ∀ a ∈ A, ∃ b ∈ A, InnerHullCompare E C seed b a

private def traceEdgeDef : SetTheorySemisentence 4 := innerHullCompareDef (“a b. a ∈ b”)

def innerBadPointDef : SetTheorySemisentence 3 :=
  “C seed c. ∃ A, c ∈ A ∧ ∀ a ∈ A, ∃ b ∈ A, !traceEdgeDef C seed b a”

theorem innerBadPoint_defines : ℒₛₑₜ-relation₃[V] InnerBadPoint via innerBadPointDef := by
  have membership : ℒₛₑₜ-relation[V] E via “a b. a ∈ b” := .mk fun v => by simp
  have reads (C s b a : V) : traceEdgeDef.Eval
      (C :> s :> b :> fun _ : Fin 1 => a) Empty.elim ↔ InnerHullCompare E C s b a := by
    simpa [traceEdgeDef, Semiformula.Evalb.eq_1, Matrix.vec_single_eq_const] using
      (innerHullCompare_defines membership).iff (![C,s,b,a] : Fin 4 → V)
  exact .mk fun v => by
    simp [innerBadPointDef, InnerBadPoint, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
    exact exists_congr fun A => and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ =>
      exists_congr fun b => and_congr_right fun _ => reads (v 0) (v 1) b a

/-- A trace code is in the ill-founded part inside the constructible model
exactly when its external representative is in the ambient ill-founded part. -/
theorem Witness.inner_bad_point_iff {height κ W X U graph history square p : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (start : znth history 0 = (⟨U,graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧ Advances X (znth history n) (znth history (SetTheory.succ n)))
    (c : ConstructiblePoint X) (root : TraceCorresponds X history graph c.val p) :
    letI := class_zf X
    InnerBadPoint (basePoint X) (⟨graph,w.proper⟩ : ConstructiblePoint X) c ↔ AmbientBadPoint X history p := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let seed : Point := ⟨graph,w.proper⟩
  let Rep := TraceCorresponds X history graph
  let R (a b : V) := ∃ q r, Rep a q ∧ Rep b r ∧ AmbientCompare E X history q r
  have unique {a q r : V} (l : Rep a q) (h : Rep a r) : q = r :=
    w.correspondence_unique closed clock pairs onto each l h
  have compare (a b : Point) : InnerHullCompare (fun u v : Point => u ∈ v) C seed a b ↔ R a.val b.val :=
    w.correspondence_membership closed clock pairs onto start each a b
  constructor
  · rintro ⟨B, inB, serial⟩
    have total (x : V) (hx : x ∈ B.val) : ∃! q, Rep x q := by
      let a : Point := ⟨x,class_mem B.property hx⟩
      obtain ⟨b, _, edge⟩ := serial a hx
      obtain ⟨_,q,_,hit,_⟩ := (compare b a).mp edge
      exact ⟨q,hit,fun _ other => unique other hit⟩
    obtain ⟨A, image⟩ := replacement_rel_exists_of_mem_existsUnique B.val Rep total (traceCorresponds_definable X history graph)
    refine ⟨A,(image p).mpr ⟨c.val,inB,root⟩,fun q hq => ?_,fun q hq => ?_⟩
    · obtain ⟨_,_,hit⟩ := (image q).mp hq
      exact TraceCorresponds.node hit
    · obtain ⟨x,hx,hit⟩ := (image q).mp hq
      let a : Point := ⟨x,class_mem B.property hx⟩
      obtain ⟨b,hb,edge⟩ := serial a hx
      obtain ⟨r,q',atB,atA,desc⟩ := (compare b a).mp edge
      exact ⟨r,(image r).mpr ⟨b.val,hb,atB⟩,unique atA hit ▸ desc⟩
  · rintro ⟨A, inA, nodes, serial⟩
    obtain ⟨β, covers⟩ := w.bound_trace_representatives closed clock pairs onto start each nodes
    let stage := relativeConstructibleStage X β.val
    let B : Point := insert c (⟨stage,stage_in_class X β⟩ : Point)
    have bVal : B.val = insert c.val stage := TransitiveClass.insert_val _ _
    let belongs (z : V) := ∃ q ∈ A, Rep z q
    have defined : ℒₛₑₜ-predicate[V] belongs := by
      have repDef := traceCorresponds_definable X history graph
      have graphDef := repDef.retraction (![1,0] : Fin 2 → Fin 2)
      unfold belongs Rep
      definability
    let S := sep B.val belongs defined
    have memS {z : V} : z ∈ S ↔ z ∈ B.val ∧ belongs z := mem_sep_iff
    have externally : ∃ Y, Y ⊆ B.val ∧ c.val ∈ Y ∧ ∀ a ∈ Y, ∃ b ∈ Y, R b a := by
      refine ⟨S,fun _ h => (memS.mp h).1,memS.mpr ⟨bVal.symm ▸ mem_insert.mpr (.inl rfl),p,inA,root⟩,?_⟩
      intro a ha
      obtain ⟨_,q,hq,hit⟩ := memS.mp ha
      obtain ⟨r,hr,edge⟩ := serial q hq
      obtain ⟨b,hb,atB⟩ := covers r hr
      exact ⟨b,memS.mpr ⟨bVal.symm ▸ mem_insert.mpr (.inr hb),r,hr,atB⟩,r,q,atB,hit,edge⟩
    obtain ⟨Y,_,hy,desc⟩ := (inner_trace_bad_iff_ambient B C seed c R (fun a b _ _ => (compare a b).symm)).mpr externally
    exact ⟨Y,hy,desc⟩

end OpenTuring.Theory.I0.Iteration
