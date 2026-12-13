module
public import OpenTuring.Theory.I0.Iteration.Witness
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerCollapse
public import Foundation.FirstOrder.SetTheory.ZF.Basic
public import Foundation.Vorspiel.ExistsUnique
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.SetTheory.Coding.OrdinalFormula
public import OpenTuring.Store
public import OpenTuring.Theory.I0.Iteration.Ultrapower.DerivedUltrafilter
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerLogic
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerLos
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Init.Ext
public import Mathlib.Logic.Equiv.Defs

public section

open OpenTuring.SetTheory.Coding.SetElementarity (ordinalFormula ordinal_formula_eval)

open OpenTuring.SetTheory.Classes (base_in_class class_mem relativeConstructible_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair at_defines)

open OpenTuring.Theory.I0 (constructibleFunctionDef ultrapowerEmbeddingDef ultrapowerValueDef)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X U : V}

abbrev CollapsePoint (X U : V) := {y : V // ∃ a, Admissible X a ∧ ValueAt X U a y}

/-- The class of locally collapsed values is transitive. -/
theorem collapse_point_mem {x y : V}
    (present : ∃ a, Admissible X a ∧ ValueAt X U a y) (inside : x ∈ y) :
    ∃ a, Admissible X a ∧ ValueAt X U a x := by
  obtain ⟨a, _, value⟩ := present
  obtain ⟨codes, values, graph, _, yAt, localCollapse⟩ := (ultrapower_value_eval X U a y).mp value
  have yIn : y ∈ values := (mem_of_mem_functions localCollapse.function ((at_iff_mem_kpair _ _ _).mp yAt)).2
  have xIn : x ∈ values := localCollapse.transitive.transitive y yIn x inside
  obtain ⟨b, xPair⟩ := mem_range_iff.mp (localCollapse.onto.symm ▸ xIn)
  have bIn : b ∈ codes := (mem_of_mem_functions localCollapse.function xPair).1
  exact ⟨b, localCollapse.admissible b bIn, (ultrapower_value_eval X U b x).mpr
    ⟨codes, values, graph, bIn, (at_iff_mem_kpair _ _ _).mpr xPair, localCollapse⟩⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem admissible_definable (X : V) : ℒₛₑₜ-predicate[V] (Admissible X) := by
  let args : Fin 2 → SetTheorySemiterm V 1 := ![&X, #0]
  refine ⟨(Rew.embSubsts args) ▹ OpenTuring.Theory.I0.constructibleFunctionDef, fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have read : Semiterm.val v id ∘ args = ![X, v 0] := by
    simp [args, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  simp only [read, Admissible]

instance : TransitiveClass (fun y : V => ∃ a, Admissible X a ∧ ValueAt X U a y) where
  mem := collapse_point_mem
  defined := by
    have admissible := admissible_definable X
    have values := valueAt_definable X U
    definability

variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

omit [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem constant_graph_eq (f g : Representative X) (x : V)
    (left : ∀ t ∈ X, At E f.graph.val t x) (right : ∀ t ∈ X, At E g.graph.val t x) : f = g := by
  apply Representative.ext_graph
  have includes (f g : Representative X) (left : ∀ t ∈ X, At E f.graph.val t x)
      (right : ∀ t ∈ X, At E g.graph.val t x) : f.graph.val ⊆ g.graph.val := by
    intro p hp
    obtain ⟨t, ht, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function f.total _ hp)
    letI := IsFunction.of_mem f.total
    have eq : y = x := IsFunction.unique hp ((at_iff_mem_kpair _ _ _).mp (left t ht))
    exact eq.symm ▸ (at_iff_mem_kpair _ _ _).mp (right t ht)
  exact subset_antisymm (includes f g left right) (includes g f right left)

theorem embedding_at_eval (x : ConstructiblePoint X) (y : V) :
    MapAt X U x.val y ↔ ValueAt X U (Representative.constant x).graph.val y := by
  have eligible (f : V) : constructibleFunctionDef.Eval (X :> fun _ : Fin 1 => f) Empty.elim ↔ Admissible X f := by
    simp only [Admissible, Matrix.vec_single_eq_const]
  have value (f : V) : ultrapowerValueDef.Eval (X :> U :> f :> fun _ : Fin 1 => y) Empty.elim ↔ ValueAt X U f y := by
    simp only [ValueAt, Matrix.vec_single_eq_const]
  have reads (f t : V) : OpenTuring.SetTheory.Graphs.atDef.Eval (f :> t :> fun _ : Fin 1 => x.val) Empty.elim ↔
      At E f t x.val :=
    (eval_three OpenTuring.SetTheory.Graphs.atDef f t x.val).trans (at_defines.iff ![f, t, x.val])
  have constant (t : V) (ht : t ∈ X) : At E (Representative.constant x).graph.val t x.val := by
    let p : ConstructiblePoint X := ⟨t, class_mem (base_in_class X) ht⟩
    exact ((Representative.constant x).value_at p x ht).mp (Representative.constant_value x p ht).symm
  simp [MapAt, ultrapowerEmbeddingDef, eligible, value, reads, relativeConstructible_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  constructor
  · rintro ⟨_, g, available, agrees, evaluates⟩
    obtain ⟨f, rfl⟩ := (representative_eval X g).mp available
    have same := constant_graph_eq f (Representative.constant x) x.val agrees constant
    exact same ▸ evaluates
  · intro evaluates
    exact ⟨x.property, _,
      (representative_eval X _).mpr ⟨Representative.constant x, rfl⟩, constant, evaluates⟩

private def Represents (filter : UltrafilterOn X U) (q : Ultrapower U filter) (y : CollapsePoint X U) : Prop :=
  ∃ a, ∃ ha : Admissible X a, quotientOf filter ha = q ∧ ValueAt X U a y.val

private theorem compare_represented {filter : UltrafilterOn X U} (witnesses : ExistentialWitnesses (X := X) U)
    {q r : Ultrapower U filter} {x y : CollapsePoint X U} (left : Represents filter q x) (right : Represents filter r y) :
    (x = y ↔ q = r) ∧ (x ∈ y ↔ q ∈ r) := by
  obtain ⟨a, ha, rfl, ax⟩ := left
  obtain ⟨b, hb, rfl, atY⟩ := right
  obtain ⟨_, _, _, aIn, aAt, first⟩ := (ultrapower_value_eval X U a x.val).mp ax
  obtain ⟨_, _, _, bIn, bAt, second⟩ := (ultrapower_value_eval X U b y.val).mp atY
  have facts := first.compares filter witnesses second aIn bIn aAt bAt
  exact ⟨Subtype.ext_iff.trans (facts.1.trans (equal_iff filter ha hb)), facts.2.trans (member_iff filter ha hb)⟩

private theorem represents_unique (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (hasValue : ∀ a, Admissible X a → ∃ y, ValueAt X U a y) (q : Ultrapower U filter) :
    ∃! y, Represents filter q y := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep q
  have hf : Admissible X f.graph.val := (representative_eval X _).mpr ⟨f, rfl⟩
  obtain ⟨y, atY⟩ := hasValue _ hf
  let result : CollapsePoint X U := ⟨y, f.graph.val, hf, atY⟩
  have represents : Represents filter (ofRepresentative filter f) result :=
    ⟨f.graph.val, hf, quotientOf_representative filter f hf, atY⟩
  exact ⟨result, represents, fun _ other => ((compare_represented witnesses other represents).1).mpr rfl⟩

/-- Local values determine a single collapse of the quotient onto a
transitive class. The membership comparison is independent of the local graphs. -/
private theorem transitive_collapse (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (hasValue : ∀ a, Admissible X a → ∃ y, ValueAt X U a y) :
    ∃ e : Ultrapower U filter ≃ CollapsePoint X U,
      (∀ q, Represents filter q (e q)) ∧ (∀ a b, a ∈ b ↔ e a ∈ e b) := by
  let choose (q : Ultrapower U filter) := Classical.choose! (represents_unique filter witnesses hasValue q)
  have chosen (q : Ultrapower U filter) : Represents filter q (choose q) :=
    (Classical.choose!_eq_iff_right (represents_unique filter witnesses hasValue q)).mp rfl
  have injective : Function.Injective choose := fun q r same =>
    (compare_represented witnesses (chosen q) (chosen r)).1.mp same
  have onto : Function.Surjective choose := by
    intro y
    obtain ⟨a, ha, ay⟩ := y.property
    let q := quotientOf filter ha
    exact ⟨q, (compare_represented witnesses (chosen q) ⟨a, ha, rfl, ay⟩).1.mpr rfl⟩
  exact ⟨Equiv.ofBijective choose ⟨injective, onto⟩, chosen, fun a b =>
    (compare_represented witnesses (chosen a) (chosen b)).2.symm⟩

/-- The map taking constant functions to their collapsed values is
elementary into the transitive collapse. -/
theorem transitive_elementary (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (hasValue : ∀ a, Admissible X a → ∃ y, ValueAt X U a y) :
    ∃ j : ConstructiblePoint X → CollapsePoint X U,
      (∀ x y, MapAt X U x.val y ↔ y = (j x).val) ∧
      ∀ {n : Nat} (φ : Formula n) (args : Fin n → ConstructiblePoint X),
        φ.eval (· ∈ ·) args ↔ φ.eval (· ∈ ·) (j ∘ args) := by
  obtain ⟨e, represented, membership⟩ := transitive_collapse filter witnesses hasValue
  let j (x : ConstructiblePoint X) := e (ofRepresentative filter (Representative.constant x))
  refine ⟨j, fun x y => ?_, fun φ args => ?_⟩
  · rw [embedding_at_eval]
    let f := Representative.constant x
    have hf : Admissible X f.graph.val := (representative_eval X _).mpr ⟨f, rfl⟩
    obtain ⟨a, ha, eq, found⟩ := represented (ofRepresentative filter f)
    have same := (equal_iff filter hf ha).mpr ((quotientOf_representative filter f hf).trans eq.symm)
    obtain ⟨z, atZ⟩ := hasValue _ hf
    obtain ⟨_, _, _, left, zAt, c⟩ := (ultrapower_value_eval X U f.graph.val z).mp atZ
    obtain ⟨_, _, _, right, jAt, d⟩ := (ultrapower_value_eval X U a (j x).val).mp found
    have agreement := c.agree filter d left right zAt jAt same
    have value : ValueAt X U f.graph.val (j x).val := agreement ▸ atZ
    exact ⟨fun atY => ultrapower_value_unique filter atY value, fun eq => eq.symm ▸ value⟩
  · exact (los_constants filter witnesses φ args).symm.trans (Formula.eval_equiv e _ _ membership φ _)

/-- Transitivity is preserved by the constant map into the collapse. -/
theorem map_preserves_transitivity (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (hasValue : ∀ a, Admissible X a → ∃ y, ValueAt X U a y)
    {x : ConstructiblePoint X} {y : V} (transitive : IsTransitive x.val) (maps : MapAt X U x.val y) :
    IsTransitive y := by
  let test : Formula 1 := .universal (.universal (.imp ((.mem 0 1 : Formula 3).conjunction (.mem 1 2)) (.mem 0 2)))
  obtain ⟨j, graph, elementary⟩ := transitive_elementary filter witnesses hasValue
  have interpretation {P : V → Prop} [TransitiveClass P] (x : Subtype P) :
      test.eval (· ∈ ·) ![x] ↔
      ∀ a b : Subtype P, b.val ∈ a.val ∧ a.val ∈ x.val → b.val ∈ x.val := by
    simp only [test, Formula.eval_universal, Formula.eval_conjunction, Formula.eval]; rfl
  have source : test.eval (· ∈ ·) ![x] :=
    (interpretation x).mpr fun a b h => transitive.transitive a.val h.2 b.val h.1
  have reflected := (elementary test ![x]).mp source
  have args : j ∘ (![x] : Fin 1 → ConstructiblePoint X) = ![j x] :=
    funext fun i => Fin.cases rfl (fun j => j.elim0) i
  have law := (interpretation (j x)).mp (args ▸ reflected)
  rw [(graph x y).mp maps]
  constructor
  intro a ha b hb
  let p : CollapsePoint X U := ⟨a, collapse_point_mem (j x).property ha⟩
  let q : CollapsePoint X U := ⟨b, collapse_point_mem p.property hb⟩
  exact law p q ⟨hb, ha⟩

theorem collapse_models_zf [Nonempty (CollapsePoint X U)]
    (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (hasValue : ∀ a, Admissible X a → ∃ y, ValueAt X U a y) : (CollapsePoint X U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  obtain ⟨j, _, elementary⟩ := transitive_elementary filter witnesses hasValue
  apply models_theory_iff.mpr
  intro σ member
  apply (OpenTuring.FirstOrder.MembershipFragment.closed_eval σ).mp
  have quoted := (OpenTuring.FirstOrder.MembershipFragment.closed_eval σ).mpr (Theory.models (ConstructiblePoint X) 𝗭𝗙 member)
  have empty : j ∘ (![] : Fin 0 → ConstructiblePoint X) = ![] := Subsingleton.elim _ _
  rw [← empty]
  exact (elementary _ _).mp quoted

/-- A transitive class receiving a definable elementary embedding of the
constructible model contains every ordinal of the ambient model. -/
theorem elementary_class_contains_ordinals {T : V → Prop} [TransitiveClass T] {R : V → V → Prop}
    (relation : ℒₛₑₜ-relation[V] R) (j : ConstructiblePoint X → Subtype T)
    (graph : ∀ x y, R x.val y ↔ y = (j x).val)
    (elementary : ∀ {n : Nat} (φ : Formula n) (v : Fin n → ConstructiblePoint X),
      φ.eval (· ∈ ·) v ↔ φ.eval (· ∈ ·) (j ∘ v)) (α : Ordinal V) : T α.val := by
  let source (β : Ordinal V) : ConstructiblePoint X := ⟨β, OpenTuring.SetTheory.Classes.ordinal_in_class X β⟩
  have ordered (β : Ordinal V) : IsOrdinal (j (source β)).val := by
    have before := (ordinal_formula_eval (fun _ ha _ hb => class_mem ha hb) (source β)).mpr β.ordinal
    have after : ordinalFormula.eval (· ∈ ·) ![j (source β)] := by
      simpa only [Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const] using
        (elementary ordinalFormula ![source β]).mp before
    exact (ordinal_formula_eval (fun _ ha _ hb => TransitiveClass.mem ha hb) (j (source β))).mp after
  let image (β : Ordinal V) : Ordinal V := (ordered β).toOrdinal
  have strict (β γ : Ordinal V) (less : β < γ) : image β < image γ := by
    let args : Fin 2 → ConstructiblePoint X := ![source β, source γ]
    have before : (args 0).val ∈ (args 1).val := Ordinal.lt_def.mp less
    have transfer := elementary (.mem 0 1) args
    simp only [Formula.eval, Function.comp_apply] at transfer
    exact transfer.mp before
  let P (b : V) := ∀ y, R b y → b ⊆ y
  have defined : ℒₛₑₜ-predicate[V] P := by
    have rev : ℒₛₑₜ-relation[V] (fun y b => R b y) := relation.retraction ![1, 0]
    unfold P
    definability
  have above : ∀ β : Ordinal V, β ≤ image β := by
    suffices ∀ β : Ordinal V, P (β : V) from fun β => this β _ ((graph (source β) _).mpr rfl)
    apply transfinite_induction P defined
    intro β smaller y atY
    have eq : y = (image β : V) := (graph (source β) y).mp atY
    rw [eq]
    intro b contained
    let γ := (β.ordinal.of_mem contained).toOrdinal
    have lower : γ ≤ image γ := smaller γ contained _ ((graph (source γ) _).mpr rfl)
    exact Ordinal.lt_def.mp (lower.trans_lt (strict γ β contained))
  exact TransitiveClass.mem (j (source α.succ)).property (Ordinal.lt_def.mp (α.lt_succ.trans_le (above α.succ)))

/-- The transitive collapse contains all ambient ordinals. Use the
definable embedding relation to perform the induction inside the model. -/
theorem collapse_contains_ordinals (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (hasValue : ∀ a, Admissible X a → ∃ y, ValueAt X U a y) (α : Ordinal V) :
    ∃ a, Admissible X a ∧ ValueAt X U a (α : V) := by
  obtain ⟨j, graph, elementary⟩ := transitive_elementary filter witnesses hasValue
  exact elementary_class_contains_ordinals (map_at_definable X U) j graph elementary α

end OpenTuring.Theory.I0.Iteration
