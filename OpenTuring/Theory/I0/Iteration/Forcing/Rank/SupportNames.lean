module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularInaccessible

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (definable_ordinal_selector)
open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Rank (cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def boundDef : SetTheorySemisentence 3 :=
  “out seq bounds. ∃ joined r, !composeDef joined seq bounds ∧ !range.dfn r joined ∧ !sUnion.dfn out r”

private def boundExpr := OpenTuring.FirstOrder.MembershipFragment.lower boundDef id Empty.elim

private theorem bound_eval (x seq bounds : V) :
    boundExpr.eval (· ∈ ·) ![x,seq,bounds] ↔ x = ⋃ˢ range (compose seq bounds) := by
  have read : boundExpr.eval (· ∈ ·) ![x,seq,bounds] ↔ boundDef.Evalb ![x,seq,bounds] := by
    simpa only [boundExpr,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using
      OpenTuring.FirstOrder.MembershipFragment.lower_eval (V := V) boundDef id Empty.elim ![x,seq,bounds]
  apply read.trans
  simp [boundDef,compose_defines.iff,range.defined.iff,sUnion.defined.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

variable [Countable V] {Q o one : V}
variable (tr : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
variable (re : ∀ p ∈ Q, Refines o p p) (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines o p one)

include inQ top in
/-- A name for a short sequence of checked ground objects has a single
strict ground bound on the corresponding ordinal labels whenever it
evaluates to a sequence of the specified type. -/
theorem small_forcing_bounds_labelled_sequence {P B : V} (α δ : Ordinal V) (low : α < δ)
    (big : Iteration.Inaccessible δ.val) (small : Q ∈ cumulativeLevel δ.val) (labels : B ∈ δ.val ^ P) (s : V) :
    ∃ b ∈ δ.val, ∀ H : GroundGeneric Q (Refines o),
      letI := generic_extension_zf tr H re inQ top
      let N := genericNameModel tr H re
      let f := check tr H re one
      N.val s ∈ f P ^ f α.val →
      ∀ p ∈ P, f p ∈ range (N.val s) → value B p ∈ b := by
  let v : Fin 2 → V := ![s,checkName one B]
  have reads (H : GroundGeneric Q (Refines o)) (x : GenericExtension tr H re) :
      letI := generic_extension_zf tr H re inQ top
      let N := genericNameModel tr H re
      boundExpr.eval (· ∈ ·) (x :> N.val ∘ v) ↔ x = ⋃ˢ range (compose (N.val s) (check tr H re one B)) := by
    letI := generic_extension_zf tr H re inQ top
    let N := genericNameModel tr H re
    have same : (x :> N.val ∘ v) = ![x,N.val s,check tr H re one B] := by
      funext i
      have cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases cases i with rfl | rfl | rfl <;> rfl
    dsimp only
    rw [same]
    exact bound_eval _ _ _
  obtain ⟨n,read⟩ := unique_name tr re boundExpr v (fun H => by
    letI := generic_extension_zf tr H re inQ top
    exact ⟨_,(reads H _).mpr rfl,fun x hx => (reads H x).mp hx⟩)
  obtain ⟨b,hb,uniform⟩ := small_forcing_bounds_ordinal_name tr re inQ top δ big small n
  refine ⟨b,hb,fun H => ?_⟩
  letI := generic_extension_zf tr H re inQ top
  let N := genericNameModel tr H re
  let j := checkEmbedding tr H re inQ top
  let d := (j.map_ordinal δ.val δ.ordinal).toOrdinal
  change N.val s ∈ j.toEmbedding P ^ j.toEmbedding α.val →
    ∀ p ∈ P, j.toEmbedding p ∈ range (N.val s) → value B p ∈ b
  intro fn p hp hit
  let joined := compose (N.val s) (j.toEmbedding B)
  have typed := compose_function fn (j.map_function labels)
  have dBig : Iteration.Inaccessible d.val :=
    small_preserves_inaccessible tr H re inQ top δ big small
  have aSmall : j.toEmbedding α.val ∈ d.val := (j.mem_iff _ _).mpr low
  obtain ⟨e,he,cap⟩ := inaccessible_regular d dBig _ aSmall _ typed
  have rOrdinal : IsOrdinal (⋃ˢ range joined) :=
    IsOrdinal.sUnion fun z hz => d.ordinal.of_mem (range_subset_of_mem_function typed z hz)
  have sub : (⋃ˢ range joined) ⊆ e := by
    intro z hz
    obtain ⟨t,ht,zt⟩ := mem_sUnion_iff.mp hz
    exact (d.ordinal.of_mem he).toIsTransitive.transitive _ (cap t ht) _ zt
  have inside : (⋃ˢ range joined) ∈ d.val := lt_of_le_of_lt
    (show rOrdinal.toOrdinal ≤ (d.ordinal.of_mem he).toOrdinal from sub) (show (d.ordinal.of_mem he).toOrdinal < d from he)
  have named : N.val n = ⋃ˢ range joined := (reads H _).mp (read H)
  have bound : (⋃ˢ range joined) ∈ j.toEmbedding b := named ▸ uniform H (named.symm ▸ inside)
  letI := IsFunction.of_mem labels
  obtain ⟨k,edge⟩ := mem_range_iff.mp hit
  have next := (j.edge_iff B p (value B p)).mpr (function_value_entry labels hp)
  have entry : (⟨k,j.toEmbedding (value B p)⟩ₖ : GenericExtension tr H re) ∈ joined :=
    kpair_mem_compose_iff.mpr ⟨_,edge,next⟩
  have subBound : j.toEmbedding (value B p) ⊆ ⋃ˢ range joined :=
    fun z hz => mem_sUnion_iff.mpr ⟨_,mem_range_of_kpair_mem entry,hz⟩
  let bOrd := (j.map_ordinal b (δ.ordinal.of_mem hb)).toOrdinal
  let valOrd := (j.map_ordinal _ (δ.ordinal.of_mem (mem_of_mem_functions labels (function_value_entry labels hp)).2)).toOrdinal
  have upper : rOrdinal.toOrdinal < bOrd := Ordinal.lt_def.mpr bound
  have lower : valOrd ≤ rOrdinal.toOrdinal := Ordinal.le_def.mpr subBound
  exact (j.mem_iff _ _).mp (Ordinal.lt_def.mp (lt_of_le_of_lt lower upper))

end OpenTuring.SetTheory.Forcing

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Each full condition has a least ordinal bound on its nonempty
coordinates at a designated direct cut. This function is a ground set. -/
theorem direct_support_graph {steps cuts : V} (c b : Ordinal V) (cut : c.val ∈ cuts) (fits : c ≤ b) :
    ∃ labels ∈ c.val ^ limitPoset steps cuts b.val,
      ∀ p ∈ limitPoset steps cuts b.val, ∀ i ∈ c.val, i ∉ value labels p → value p i = ∅ := by
  let bound (p t : V) := t ∈ c.val ∧ ∀ i ∈ c.val, i ∉ t → value p i = ∅
  have d : ℒₛₑₜ-relation[V] bound := by unfold bound; definability
  obtain ⟨F,dF,select⟩ := definable_ordinal_selector bound d
  let P := limitPoset steps cuts b.val
  have valid (p : V) (hp : p ∈ P) : bound p (F p) := by
    obtain ⟨t,ht,support⟩ := (mem_limit.mp hp).support c.val cut c.ordinal fits
    exact ((select p).resolve_right (fun no => no.1 ⟨t,c.ordinal.of_mem ht,ht,support⟩)).2.1
  let f := functionGraphOver P F dF
  have fn : f ∈ c.val ^ P := functionGraphOver_function _ _ _ _ fun p hp => (valid p hp).1
  letI := IsFunction.of_mem fn
  refine ⟨f,fn,fun p hp i hi late => (valid p hp).2 i hi ?_⟩
  have read : value f p = F p := value_of_entry ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hp,rfl⟩)
  exact read ▸ late

end OpenTuring.SetTheory.Forcing.Iteration
