module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerLos

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible relativeConstructible_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Classes (ultrapowerEqDef ultrapowerMemDef)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair at_defines At_definable)

open OpenTuring.Theory.I0 (constructibleFunctionDef ultrapowerValueDef realizesUltrapowerDef)
open OpenTuring.SetTheory.Graphs (functionGraph_defines)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

@[expose] def Admissible (X a : V) : Prop := constructibleFunctionDef.Evalb ![X, a]
@[expose] def CodeEqual (U a b : V) : Prop := ultrapowerEqDef.Evalb ![U, a, b]
@[expose] def CodeMember (U a b : V) : Prop := ultrapowerMemDef.Evalb ![U, a, b]
@[expose] def ValueAt (X U a y : V) : Prop := ultrapowerValueDef.Evalb ![X, U, a, y]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem code_definable (U : V) (form : SetTheorySemisentence 3) :
    ℒₛₑₜ-relation[V] (fun a b => form.Evalb ![U, a, b]) := by
  let args : Fin 3 → SetTheorySemiterm V 2 := ![&U, #0, #1]
  refine ⟨(Rew.embSubsts args) ▹ form, fun e => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have read : Semiterm.val e id ∘ args = ![U, e 0, e 1] := by
    simp [args, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  rw [read]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem equal_definable (U : V) : ℒₛₑₜ-relation[V] (CodeEqual U) :=
  code_definable U ultrapowerEqDef

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem member_definable (U : V) : ℒₛₑₜ-relation[V] (CodeMember U) :=
  code_definable U ultrapowerMemDef

set_option maxRecDepth 2048 in
omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem valueAt_definable (X U : V) : ℒₛₑₜ-relation[V] (ValueAt X U) := by
  let args : Fin 4 → SetTheorySemiterm V 2 := ![&X, &U, #0, #1]
  refine ⟨(Rew.embSubsts args) ▹ ultrapowerValueDef, fun e => ?_⟩
  change ((Rew.embSubsts args) ▹ ultrapowerValueDef).Eval e id ↔ ValueAt X U (e 0) (e 1)
  rw [Semiformula.eval_embSubsts]
  have read : Semiterm.val e id ∘ args = ![X, U, e 0, e 1] := by
    simp [args, Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def]
  simpa only [read, ValueAt]

structure LocalCollapse (X U codes values graph : V) : Prop where
  transitive : IsTransitive values
  function : graph ∈ values ^ codes
  onto : range graph = values
  admissible : ∀ a ∈ codes, Admissible X a
  respects : ∀ a ∈ codes, ∀ b ∈ codes, ∀ x y,
    At E graph a x → At E graph b y → ((x = y ↔ CodeEqual U a b) ∧ (x ∈ y ↔ CodeMember U a b))
  closed : ∀ b ∈ codes, ∀ a, Admissible X a → CodeMember U a b → ∃ r ∈ codes, CodeEqual U a r

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_two (form : SetTheorySemisentence 2) (x y : V) :
    form.Eval (x :> fun _ : Fin 1 => y) Empty.elim ↔ form.Evalb ![x, y] :=
  Iff.of_eq (congrArg (fun env => form.Eval env Empty.elim) (by rw [Matrix.vec_single_eq_const]))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_three (form : SetTheorySemisentence 3) (x y z : V) :
    form.Eval (x :> y :> fun _ : Fin 1 => z) Empty.elim ↔ form.Evalb ![x, y, z] :=
  Iff.of_eq (congrArg (fun env => form.Eval env Empty.elim) (by rw [Matrix.vec_single_eq_const]))

theorem ultrapower_value_eval (X U a y : V) : ultrapowerValueDef.Evalb ![X, U, a, y] ↔
    ∃ codes values graph : V, a ∈ codes ∧ At E graph a y ∧ LocalCollapse X U codes values graph := by
  have readAt (g a y : V) : OpenTuring.SetTheory.Graphs.atDef.Eval (g :> a :> fun _ : Fin 1 => y) Empty.elim ↔ At E g a y :=
    (eval_three OpenTuring.SetTheory.Graphs.atDef g a y).trans (at_defines.iff ![g, a, y])
  have eligible (X a : V) : constructibleFunctionDef.Eval (X :> fun _ : Fin 1 => a) Empty.elim ↔ Admissible X a :=
    eval_two constructibleFunctionDef X a
  have equal (U a b : V) : ultrapowerEqDef.Eval (U :> a :> fun _ : Fin 1 => b) Empty.elim ↔ CodeEqual U a b :=
    eval_three ultrapowerEqDef U a b
  have member (U a b : V) : ultrapowerMemDef.Eval (U :> a :> fun _ : Fin 1 => b) Empty.elim ↔ CodeMember U a b :=
    eval_three ultrapowerMemDef U a b
  simp [ultrapowerValueDef, readAt, eligible, equal, member, IsTransitive.defined.iff, OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,
    range.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  constructor
  · rintro ⟨r, inside, g, value, ordered, function, available, respects, closed⟩
    exact ⟨r, inside, range g, g, value, ordered, function, rfl, available, respects, closed⟩
  · rintro ⟨r, inside, v, g, value, ordered, function, rangeEq, available, respects, closed⟩
    subst v
    exact ⟨r, inside, g, value, ordered, function, available, respects, closed⟩

variable {X U : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def quotientOf (filter : UltrafilterOn X U) {a : V} (admissible : Admissible X a) :
    Ultrapower U filter := ofRepresentative filter (Classical.choose ((representative_eval X a).mp admissible))

omit [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem quotientOf_representative (filter : UltrafilterOn X U) (f : Representative X) (ha : Admissible X f.graph.val) :
    quotientOf filter ha = ofRepresentative filter f := by
  unfold quotientOf
  exact congrArg (ofRepresentative filter)
    (Representative.ext_graph (Classical.choose_spec ((representative_eval X f.graph.val).mp ha)))

theorem equal_iff (filter : UltrafilterOn X U) {a b : V} (ha : Admissible X a) (hb : Admissible X b) :
    CodeEqual U a b ↔ quotientOf filter ha = quotientOf filter hb := by
  let f := Classical.choose ((representative_eval X a).mp ha)
  let g := Classical.choose ((representative_eval X b).mp hb)
  have fCode : f.graph.val = a := Classical.choose_spec ((representative_eval X a).mp ha)
  have gCode : g.graph.val = b := Classical.choose_spec ((representative_eval X b).mp hb)
  change CodeEqual U a b ↔ ofRepresentative filter f = ofRepresentative filter g
  simpa only [CodeEqual, fCode, gCode] using quotient_equal_code filter f g

theorem member_iff (filter : UltrafilterOn X U) {a b : V} (ha : Admissible X a) (hb : Admissible X b) :
    CodeMember U a b ↔ quotientOf filter ha ∈ quotientOf filter hb := by
  let f := Classical.choose ((representative_eval X a).mp ha)
  let g := Classical.choose ((representative_eval X b).mp hb)
  have fCode : f.graph.val = a := Classical.choose_spec ((representative_eval X a).mp ha)
  have gCode : g.graph.val = b := Classical.choose_spec ((representative_eval X b).mp hb)
  change CodeMember U a b ↔ ofRepresentative filter f ∈ ofRepresentative filter g
  simpa only [CodeMember, fCode, gCode] using quotient_member_code filter f g

theorem raw_extensionality (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    {a b : V} (ha : Admissible X a) (hb : Admissible X b)
    (members : ∀ t, Admissible X t → (CodeMember U t a ↔ CodeMember U t b)) : CodeEqual U a b := by
  letI := ultrapower_models_zf filter witnesses
  apply (equal_iff filter ha hb).mpr
  apply mem_ext_iff.mpr
  intro t
  obtain ⟨f, rfl⟩ := Quotient.exists_rep t
  have belongs : Admissible X f.graph.val := (representative_eval X _).mpr ⟨f, rfl⟩
  change ofRepresentative filter f ∈ quotientOf filter ha ↔ ofRepresentative filter f ∈ quotientOf filter hb
  rw [← quotientOf_representative filter f belongs]
  exact (member_iff filter belongs ha).symm.trans ((members _ belongs).trans (member_iff filter belongs hb))

omit [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem LocalCollapse.value_mem {codes values graph a x : V} (c : LocalCollapse X U codes values graph)
    (entry : At E graph a x) : x ∈ values :=
  (mem_of_mem_functions c.function ((at_iff_mem_kpair _ _ _).mp entry)).2

private theorem match_predecessor (filter : UltrafilterOn X U) {r v g r' v' g' a b x y t : V}
    (first : LocalCollapse X U r v g) (second : LocalCollapse X U r' v' g')
    (ha : a ∈ r) (hb : b ∈ r') (left : At E g a x) (right : At E g' b y) (agree : CodeEqual U a b)
    (member : t ∈ x) : ∃ p ∈ r, ∃ q ∈ r', ∃ s ∈ y, At E g p t ∧ At E g' q s ∧ CodeEqual U p q := by
  have inside := first.transitive.transitive x (first.value_mem left) t member
  obtain ⟨p, entry⟩ := mem_range_iff.mp (first.onto.symm ▸ inside)
  have hp := (mem_of_mem_functions first.function entry).1
  have reads := (at_iff_mem_kpair _ _ _).mpr entry
  have related := (first.respects p hp a ha t x reads left).2.mp member
  have image := (member_iff filter (first.admissible p hp) (first.admissible a ha)).mp related
  have origin := (equal_iff filter (first.admissible a ha) (second.admissible b hb)).mp agree
  rw [origin] at image
  have inB := (member_iff filter (first.admissible p hp) (second.admissible b hb)).mpr image
  obtain ⟨q, hq, equivalent⟩ := second.closed b hb p (first.admissible p hp) inB
  have images := (equal_iff filter (first.admissible p hp) (second.admissible q hq)).mp equivalent
  rw [images] at image
  have inQ := (member_iff filter (second.admissible q hq) (second.admissible b hb)).mpr image
  obtain ⟨s, _, assigned⟩ := exists_of_mem_function second.function q hq
  have atS := (at_iff_mem_kpair _ _ _).mpr assigned
  exact ⟨p, hp, q, hq, s, (second.respects q hq b hb s y atS right).2.mpr inQ, reads, atS, equivalent⟩

/-- Two local collapses give the same result for equivalent functions.
Foundation is applied to a set of disagreeing values of the first collapse. -/
theorem LocalCollapse.agree (filter : UltrafilterOn X U) {r v g r' v' g' a b x y : V}
    (first : LocalCollapse X U r v g) (second : LocalCollapse X U r' v' g')
    (ha : a ∈ r) (hb : b ∈ r') (left : At E g a x) (right : At E g' b y) (equal : CodeEqual U a b) : x = y := by
  by_contra differs
  let mismatch (u : V) := ∃ p ∈ r, ∃ q ∈ r', ∃ s,
    At E g p u ∧ At E g' q s ∧ CodeEqual U p q ∧ u ≠ s
  have defined : ℒₛₑₜ-predicate[V] mismatch := by
    have rel := equal_definable U
    have reads := At_definable (V := V)
    unfold mismatch
    definability
  let failures := sep v mismatch defined
  have spec (u : V) : u ∈ failures ↔ u ∈ v ∧ mismatch u := by simp [failures, mem_sep_iff]
  letI : IsNonempty failures := ⟨x, (spec x).mpr ⟨first.value_mem left, a, ha, b, hb, y, left, right, equal, differs⟩⟩
  obtain ⟨u, failing, minimal⟩ := SetTheory.foundation failures
  obtain ⟨_, p, hp, q, hq, s, pAt, qAt, same, distinct⟩ := (spec u).mp failing
  have reverse : CodeEqual U q p := (equal_iff filter (second.admissible q hq) (first.admissible p hp)).mpr
    (((equal_iff filter (first.admissible p hp) (second.admissible q hq)).mp same).symm)
  apply distinct
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro belongs
    obtain ⟨a, ha, b, hb, other, atOther, av, bv, equivalent⟩ :=
      match_predecessor filter first second hp hq pAt qAt same belongs
    have eq : t = other := by
      by_contra ne
      exact minimal t ((spec t).mpr ⟨first.value_mem av, a, ha, b, hb, other, av, bv, equivalent, ne⟩) belongs
    exact eq.symm ▸ atOther
  · intro belongs
    obtain ⟨b, hb, a, ha, other, atOther, bv, av, equivalent⟩ :=
      match_predecessor filter second first hq hp qAt pAt reverse belongs
    have eq : other = t := by
      by_contra ne
      have same : CodeEqual U a b := (equal_iff filter (first.admissible a ha) (second.admissible b hb)).mpr
        (((equal_iff filter (second.admissible b hb) (first.admissible a ha)).mp equivalent).symm)
      exact minimal other ((spec other).mpr ⟨first.value_mem av, a, ha, b, hb, t, av, bv, same, ne⟩) atOther
    exact eq ▸ atOther

theorem ultrapower_value_unique (filter : UltrafilterOn X U) {a y z : V}
    (first : ultrapowerValueDef.Evalb ![X, U, a, y]) (second : ultrapowerValueDef.Evalb ![X, U, a, z]) : y = z := by
  obtain ⟨_, _, _, left, yAt, m⟩ := (ultrapower_value_eval X U a y).mp first
  obtain ⟨_, _, _, right, zAt, n⟩ := (ultrapower_value_eval X U a z).mp second
  exact m.agree filter n left right yAt zAt ((equal_iff filter (m.admissible a left) (n.admissible a right)).mpr rfl)

private theorem predecessor_of_same_value (filter : UltrafilterOn X U) {r v g r' v' g' a b u t : V}
    (first : LocalCollapse X U r v g) (second : LocalCollapse X U r' v' g')
    (ha : a ∈ r) (hb : b ∈ r') (left : At E g a u) (right : At E g' b u)
    (predecessors : ∀ s ∈ u, ∀ p ∈ r, ∀ q ∈ r', At E g p s → At E g' q s → CodeEqual U p q)
    (ht : Admissible X t) (member : CodeMember U t a) : CodeMember U t b := by
  obtain ⟨p, hp, same⟩ := first.closed a ha t ht member
  have equivalent := (equal_iff filter ht (first.admissible p hp)).mp same
  have memberAt := (member_iff filter ht (first.admissible a ha)).mp member
  rw [equivalent] at memberAt
  have raw := (member_iff filter (first.admissible p hp) (first.admissible a ha)).mpr memberAt
  obtain ⟨s, _, firstPair⟩ := exists_of_mem_function first.function p hp
  have pAt := (at_iff_mem_kpair _ _ _).mpr firstPair
  have inside := (first.respects p hp a ha s u pAt left).2.mpr raw
  have inSecond := second.transitive.transitive u (second.value_mem right) _ inside
  obtain ⟨q, secondPair⟩ := mem_range_iff.mp (second.onto.symm ▸ inSecond)
  have hq := (mem_of_mem_functions second.function secondPair).1
  have qAt := (at_iff_mem_kpair _ _ _).mpr secondPair
  have next := (second.respects q hq b hb s u qAt right).2.mp inside
  have compared := (equal_iff filter (first.admissible p hp) (second.admissible q hq)).mp
    (predecessors s inside p hp q hq pAt qAt)
  exact (member_iff filter ht (second.admissible b hb)).mpr
    ((equivalent.trans compared).symm ▸ (member_iff filter (second.admissible q hq) (second.admissible b hb)).mp next)

/-- Once the ultrapower is extensional, equal values from separate
local collapses also reflect equality of the two representative codes. -/
theorem LocalCollapse.reflects_agreement (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    {r v g r' v' g' a b x : V} (first : LocalCollapse X U r v g) (second : LocalCollapse X U r' v' g')
    (ha : a ∈ r) (hb : b ∈ r') (left : At E g a x) (right : At E g' b x) : CodeEqual U a b := by
  by_contra differs
  let mismatch (u : V) := ∃ p ∈ r, ∃ q ∈ r', At E g p u ∧ At E g' q u ∧ ¬CodeEqual U p q
  have defined : ℒₛₑₜ-predicate[V] mismatch := by
    have rel := equal_definable U
    have reads := At_definable (V := V)
    unfold mismatch
    definability
  let failures := sep v mismatch defined
  have spec (u : V) : u ∈ failures ↔ u ∈ v ∧ mismatch u := by simp [failures, mem_sep_iff]
  letI : IsNonempty failures := ⟨x, (spec x).mpr ⟨first.value_mem left, a, ha, b, hb, left, right, differs⟩⟩
  obtain ⟨u, failing, minimal⟩ := SetTheory.foundation failures
  obtain ⟨_, p, hp, q, hq, pAt, qAt, distinct⟩ := (spec u).mp failing
  have smaller (s : V) (below : s ∈ u) (p' : V) (hp' : p' ∈ r) (q' : V) (hq' : q' ∈ r')
      (firstAt : At E g p' s) (secondAt : At E g' q' s) : CodeEqual U p' q' := by
    by_contra ne
    exact minimal s ((spec s).mpr ⟨first.value_mem firstAt, p', hp', q', hq', firstAt, secondAt, ne⟩) below
  have reverse (s : V) (below : s ∈ u) (q' : V) (hq' : q' ∈ r') (p' : V) (hp' : p' ∈ r)
      (secondAt : At E g' q' s) (firstAt : At E g p' s) : CodeEqual U q' p' := by
    apply (equal_iff filter (second.admissible q' hq') (first.admissible p' hp')).mpr
    exact ((equal_iff filter (first.admissible p' hp') (second.admissible q' hq')).mp
      (smaller s below p' hp' q' hq' firstAt secondAt)).symm
  apply distinct
  apply raw_extensionality filter witnesses (first.admissible p hp) (second.admissible q hq)
  intro t ht
  exact ⟨predecessor_of_same_value filter first second hp hq pAt qAt smaller ht,
    predecessor_of_same_value filter second first hq hp qAt pAt reverse ht⟩

/-- Local collapses can be compared even when their representative sets
are different. These are the two comparisons in `realizesUltrapowerDef`. -/
theorem LocalCollapse.compares (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    {r v g r' v' g' a b x y : V} (first : LocalCollapse X U r v g) (second : LocalCollapse X U r' v' g')
    (ha : a ∈ r) (hb : b ∈ r') (left : At E g a x) (right : At E g' b y) :
    (x = y ↔ CodeEqual U a b) ∧ (x ∈ y ↔ CodeMember U a b) := by
  refine ⟨⟨?_, first.agree filter second ha hb left right⟩, ?_⟩
  · rintro rfl
    exact first.reflects_agreement filter witnesses second ha hb left right
  · constructor
    · intro contained
      have present := second.transitive.transitive y (second.value_mem right) x contained
      obtain ⟨c, entry⟩ := mem_range_iff.mp (second.onto.symm ▸ present)
      have hc := (mem_of_mem_functions second.function entry).1
      have cAt := (at_iff_mem_kpair _ _ _).mpr entry
      have same := first.reflects_agreement filter witnesses second ha hc left cAt
      have trueIn := (second.respects c hc b hb x y cAt right).2.mp contained
      have hEq := (equal_iff filter (first.admissible a ha) (second.admissible c hc)).mp same
      have hIn := (member_iff filter (second.admissible c hc) (second.admissible b hb)).mp trueIn
      exact (member_iff filter (first.admissible a ha) (second.admissible b hb)).mpr (hEq.symm ▸ hIn)
    · intro member
      obtain ⟨c, hc, same⟩ := second.closed b hb a (first.admissible a ha) member
      obtain ⟨z, _, entry⟩ := exists_of_mem_function second.function c hc
      have cAt := (at_iff_mem_kpair _ _ _).mpr entry
      have hEq := (equal_iff filter (first.admissible a ha) (second.admissible c hc)).mp same
      have hIn := (member_iff filter (first.admissible a ha) (second.admissible b hb)).mp member
      have cIn := (member_iff filter (second.admissible c hc) (second.admissible b hb)).mpr (hEq ▸ hIn)
      exact (first.agree filter second ha hc left cAt same).symm ▸
        (second.respects c hc b hb z y cAt right).2.mpr cIn

theorem represented_values_compare (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    {f g : Representative X} {y z : V} (first : ValueAt X U f.graph.val y) (second : ValueAt X U g.graph.val z) :
    (y = z ↔ EqualModulo U f g) ∧ (y ∈ z ↔ MemberModulo U f g) := by
  obtain ⟨_, _, _, hf, fy, firstCollapse⟩ := (ultrapower_value_eval X U f.graph.val y).mp first
  obtain ⟨_, _, _, hg, gz, secondCollapse⟩ := (ultrapower_value_eval X U g.graph.val z).mp second
  have reads := firstCollapse.compares filter witnesses secondCollapse hf hg fy gz
  exact ⟨reads.1.trans ((quotient_equal_code filter f g).trans (quotient_equal filter f g)),
    reads.2.trans ((quotient_member_code filter f g).trans (quotient_member filter f g))⟩

/-- The target's collapse predicate specifies total, surjective values
and compares them by the two pointwise ultrafilter relations. -/
theorem realizes_ultrapower_eval (X U : V) : realizesUltrapowerDef.Evalb ![X, U] ↔
    (∀ f, Admissible X f → ∃! y, RelativeConstructible X y ∧ ValueAt X U f y) ∧
    (∀ y, RelativeConstructible X y → ∃ f, Admissible X f ∧ ValueAt X U f y) ∧
    (∀ f g, Admissible X f → Admissible X g → ∀ y z,
      ValueAt X U f y → ValueAt X U g z →
      RelativeConstructible X y ∧ RelativeConstructible X z ∧
        ((y = z ↔ CodeEqual U f g) ∧ (y ∈ z ↔ CodeMember U f g))) := by
  have reads (X U a y : V) : ultrapowerValueDef.Eval (X :> U :> a :> fun _ : Fin 1 => y) Empty.elim ↔ ValueAt X U a y := by
    simp only [ValueAt, Matrix.vec_single_eq_const]
  have eligible (X a : V) : constructibleFunctionDef.Eval (X :> fun _ : Fin 1 => a) Empty.elim ↔ Admissible X a := by
    simp only [Admissible, Matrix.vec_single_eq_const]
  have equal (U a b : V) : ultrapowerEqDef.Eval (U :> a :> fun _ : Fin 1 => b) Empty.elim ↔ CodeEqual U a b := by
    simp only [CodeEqual, Matrix.vec_single_eq_const]
  have member (U a b : V) : ultrapowerMemDef.Eval (U :> a :> fun _ : Fin 1 => b) Empty.elim ↔ CodeMember U a b := by
    simp only [CodeMember, Matrix.vec_single_eq_const]
  simp [realizesUltrapowerDef, reads, eligible, equal, member, relativeConstructible_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- Existence of the local values and coverage of the constructible class
suffice for the specific ultrapower-collapse predicate of the target. -/
theorem realizes_from_local_values (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (hasValue : ∀ a, Admissible X a → ∃ y, RelativeConstructible X y ∧ ValueAt X U a y)
    (covers : ∀ y, RelativeConstructible X y → ∃ a, Admissible X a ∧ ValueAt X U a y) :
    realizesUltrapowerDef.Evalb ![X, U] := by
  have unique (a y z : V) (first : ValueAt X U a y) (second : ValueAt X U a z) : y = z :=
    ultrapower_value_unique filter first second
  have classValue (a y : V) (admissible : Admissible X a) (value : ValueAt X U a y) : RelativeConstructible X y := by
    obtain ⟨w, known, agrees⟩ := hasValue a admissible
    exact unique a w y agrees value ▸ known
  apply (realizes_ultrapower_eval X U).mpr
  refine ⟨fun a ha => ?_, covers, fun a b ha hb x y xv yv => ?_⟩
  · obtain ⟨y, inClass, value⟩ := hasValue a ha
    exact ⟨y, ⟨inClass, value⟩, fun z matchValue => unique a z y matchValue.2 value⟩
  · obtain ⟨_, _, _, atA, left, first⟩ := (ultrapower_value_eval X U a x).mp xv
    obtain ⟨_, _, _, atB, right, second⟩ := (ultrapower_value_eval X U b y).mp yv
    exact ⟨classValue a x ha xv, classValue b y hb yv, first.compares filter witnesses second atA atB left right⟩

end OpenTuring.Theory.I0.Iteration
