module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Theta

public section

open OpenTuring.SetTheory.Classes (class_mem relativeConstructibleStage relativeConstructibleStage_defines stages_subset)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint RelativeStage includeStage class_zf)

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Classes (relativeConstructibleStageDef)
open OpenTuring.SetTheory.Forcing OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def StageTest (φ : Formula 2) (C A α : V) : Prop :=
  let S := relativeConstructibleStage C α
  ∃ c a : Domain (fun x y : V => x ∈ y) S, c.val = C ∧ a.val = A ∧ φ.eval (domainMem S) ![c,a]

@[expose] def stageTestDef (φ : Formula 2) : SetTheorySemisentence 3 :=
  let restricted := toFormula φ.restrictTo
  “C A α. ∃ S, !relativeConstructibleStageDef S C α ∧ C ∈ S ∧ A ∈ S ∧ !restricted C A S”

theorem stageTest_defines (φ : Formula 2) : ℒₛₑₜ-relation₃[V] (StageTest φ) via stageTestDef φ := by
  refine .mk fun v => ?_
  let C := v 0
  let A := v 1
  let S := relativeConstructibleStage C (v 2)
  have read (c a : Domain (fun x y : V => x ∈ y) S) :
      (toFormula φ.restrictTo).Evalb ![c.val,a.val,S] ↔ φ.eval (domainMem S) ![c,a] := by
    have args : Fin.snoc (fun i => ((![c,a] : Fin 2 → Domain (fun x y : V => x ∈ y) S) i).val) S = ![c.val,a.val,S] := by
      funext i; fin_cases i <;> rfl
    rw [toFormula_eval,← args]
    exact φ.eval_restrictTo (· ∈ ·) S ![c,a]
  have decoded : (stageTestDef φ).Evalb v ↔ C ∈ S ∧ A ∈ S ∧ (toFormula φ.restrictTo).Evalb ![C,A,S] := by
    simp [stageTestDef,relativeConstructibleStage_defines.iff,Semiformula.Evalb.eq_1,Matrix.comp_vecCons',
      Function.comp_def,Matrix.vec_single_eq_const,C,A,S]
  refine decoded.trans ⟨fun ⟨hc,ha,law⟩ => ⟨⟨C,hc⟩,⟨A,ha⟩,rfl,rfl,(read _ _).mp law⟩,?_⟩
  rintro ⟨c,a,hc,ha,law⟩
  exact ⟨(congrArg (fun z => z ∈ S) hc).mp c.property,(congrArg (fun z => z ∈ S) ha).mp a.property,(congrArg₂ (fun x y : V => (toFormula φ.restrictTo).Evalb ![x,y,S]) hc ha).mp ((read c a).mpr law)⟩

private def someStageDef (φ : Formula 2) : SetTheorySemisentence 2 :=
  let test := stageTestDef φ
  “C A. ∃ α, !IsOrdinal.dfn α ∧ !test C A α”

private def boundedStageDef (φ : Formula 2) : SetTheorySemisentence 3 :=
  let test := stageTestDef φ
  “C A θ. ∃ α ∈ θ, !IsOrdinal.dfn α ∧ !test C A α”

private theorem someStage_eval (φ : Formula 2) (C A : V) : (someStageDef φ).Evalb ![C,A] ↔
    ∃ α : Ordinal V, StageTest φ C A α.val := by
  simp [someStageDef,(stageTest_defines φ).iff,IsOrdinal.defined.iff,Matrix.comp_vecCons',Function.comp_def,
    Matrix.vec_single_eq_const,-Subtype.exists]
  exact ⟨fun ⟨x,h,r⟩ => ⟨h.toOrdinal,r⟩,fun ⟨x,r⟩ => ⟨x.val,x.ordinal,r⟩⟩

private theorem boundedStage_eval (φ : Formula 2) (C A θ : V) : (boundedStageDef φ).Evalb ![C,A,θ] ↔
    ∃ α : Ordinal V, α.val ∈ θ ∧ StageTest φ C A α.val := by
  simp [boundedStageDef,(stageTest_defines φ).iff,IsOrdinal.defined.iff,Matrix.comp_vecCons',Function.comp_def,
    Matrix.vec_single_eq_const,-Subtype.exists]
  exact ⟨fun ⟨x,h,o,r⟩ => ⟨o.toOrdinal,h,r⟩,fun ⟨x,h,r⟩ => ⟨x.val,h,x.ordinal,r⟩⟩

theorem true_in_mapped_set {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (j : MembershipEndEmbedding V M) (φ : Formula 2) {C A : V} (tr : IsTransitive C) (α : Ordinal V)
    (holds : StageTest φ C A α.val) : StageTest φ (j.toEmbedding C) (j.toEmbedding A) (j.toEmbedding α.val) := by
  let S := relativeConstructibleStage C α.val
  obtain ⟨c,a,hc,ha,truth⟩ := holds
  let f (x : Domain (fun x y : V => x ∈ y) S) : Domain (fun x y : M => x ∈ y) (j.toEmbedding S) :=
    ⟨j.toEmbedding x.val,(j.mem_iff _ _).mpr x.property⟩
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨y,hy,eq⟩ := (j.mem_image_iff x.val S).mp x.property
    exact ⟨⟨y,hy⟩,Subtype.ext eq.symm⟩
  let e := Equiv.ofBijective f ⟨fun x y eq => Subtype.ext (j.toEmbedding.injective (congrArg Subtype.val eq)),onto⟩
  have law := Formula.eval_equiv e (domainMem S) (domainMem (j.toEmbedding S)) (fun x y => (j.mem_iff _ _).symm) φ ![c,a]
  unfold StageTest
  rw [← OpenTuring.SetTheory.MembershipEndEmbedding.map_relative_stage j C tr α]
  exact ⟨e c,e a,congrArg j.toEmbedding hc,congrArg j.toEmbedding ha,by
    simpa only [Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const] using law.mp truth⟩

/-- Lévy reflection in L(X), read at an internal ordinal of that same
model. A prescribed stage bound can be included before reflecting. -/
theorem true_at_later_level {X : V} (tr : IsTransitive X) [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (A : ConstructiblePoint X) (start : Ordinal (ConstructiblePoint X)) (φ : Formula 2)
    (truth : φ.eval (· ∈ ·) ![basePoint X,A]) :
    ∃ β : Ordinal (ConstructiblePoint X), start < β ∧ StageTest φ (basePoint X) A β.val := by
  let Point := ConstructiblePoint X
  let C := basePoint X
  let α := ((TransitiveClass.ordinal_iff start.val).mp start.ordinal).toOrdinal
  obtain ⟨b,params⟩ := OpenTuring.SetTheory.Classes.containing_parameters (![C,A] : Fin 2 → Point)
  obtain ⟨δ,high,reflects⟩ := OpenTuring.SetTheory.Classes.reflecting_stage X (max b α)
    (OpenTuring.FirstOrder.MembershipFragment.toFormula φ)
  let d : Point := ⟨δ,OpenTuring.SetTheory.Classes.ordinal_in_class X δ⟩
  let β := ((TransitiveClass.ordinal_iff d).mpr δ.ordinal).toOrdinal
  let S := relativeConstructibleStage C d
  have actual : S.val = relativeConstructibleStage X δ.val :=
    TransitiveClass.stage_val_at_ambient_ordinal C tr (OpenTuring.SetTheory.Classes.ordinal_in_class X) δ
  have growth := stages_subset X (le_trans (le_max_left b α) (le_of_lt high))
  have base : X ∈ relativeConstructibleStage X δ.val := growth X (params 0)
  have named : A.val ∈ relativeConstructibleStage X δ.val := growth A.val (params 1)
  let env : Fin 2 → RelativeStage X δ := ![⟨X,base⟩,⟨A.val,named⟩]
  have names : includeStage X δ ∘ env = ![C,A] := by funext i; fin_cases i <;> rfl
  have read := reflects env
  simp only [OpenTuring.FirstOrder.MembershipFragment.toFormula_eval] at read
  rw [names] at read
  have membership (z : RelativeStage X δ) : z.val ∈ S.val := (congrArg (fun t : V => z.val ∈ t) actual).mpr z.property
  let eqv : RelativeStage X δ ≃ Domain (fun x y : Point => x ∈ y) S :=
    { toFun := fun z => ⟨⟨z.val,class_mem S.property (membership z)⟩,membership z⟩
      invFun := fun z => ⟨z.val.val,actual ▸ (show z.val.val ∈ S.val from z.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have law := Formula.eval_equiv eqv _ (domainMem S) (fun _ _ => Iff.rfl) φ env
  have mapped : eqv ∘ env = ![eqv (env 0), eqv (env 1)] := by funext i; fin_cases i <;> rfl
  rw [mapped] at law
  exact ⟨β,(show α < δ from lt_of_le_of_lt (le_max_right b α) high),eqv (env 0),eqv (env 1),rfl,rfl,law.mp (read.mpr truth)⟩

attribute [local instance] stageSetStructure

/-- Any fixed theory witnessed at a relative constructible stage with
the named carrier and a subset of it has a witness stage below Θ.
This applies to a finite conjunction of closure and chart conditions. -/
theorem reserve_stage_below_theta {X : V} (height : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (naturals : (ω : V) ⊆ cumulativeLevel height.val) (carrier : X = cumulativeLevel height.succ.val) (φ : Formula 2) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    ∀ A θ : Point, A.val ⊆ X → CarrierTheta C θ → (∃ α : Ordinal Point, StageTest φ C A α.val) →
      ∃ α : Ordinal Point, α.val ∈ θ ∧ StageTest φ C A α.val := by
  letI := class_zf X
  let C := basePoint X
  dsimp only
  intro A θ sub least large
  apply (boundedStage_eval φ C A θ).mp
  have source := (someStage_eval φ C A).mpr large
  have pure : (lower (someStageDef φ) id Empty.elim).eval (· ∈ ·) ![C,A] := by
    apply (show _ ↔ (someStageDef φ).Evalb ![C,A] from ?_).mpr source
    simpa only [Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1] using lower_eval (someStageDef φ) id Empty.elim ![C,A]
  refine pointed_hull_consequence height closed naturals carrier (lower (someStageDef φ) id Empty.elim) (boundedStageDef φ)
    ?_ A θ sub least pure
  intro M inst inh model T live full tr omega c a θ cTrans bounds truth
  have read : (lower (someStageDef φ) id Empty.elim).eval (fun x y : Domain (fun a b : M => a ∈ b) T => x ∈ y) ![c,a] ↔ (someStageDef φ).Evalb ![c,a] := by
    simpa only [Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1] using lower_eval (V := Domain (fun x y : M => x ∈ y) T) (someStageDef φ) id Empty.elim ![c,a]
  obtain ⟨β,hβ⟩ := (someStage_eval φ c a).mp (read.mp truth)
  let P (x : M) := x ∈ T
  letI : TransitiveClass P := ⟨fun h mem => tr.transitive _ h _ mem,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨c⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  let inc : MembershipEndEmbedding (Subtype P) M :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      mem_image := fun y x => ⟨fun h => ⟨⟨y,TransitiveClass.mem x.property h⟩,h,rfl⟩,fun ⟨z,hz,e⟩ => e.symm ▸ hz⟩ }
  let α := ((TransitiveClass.ordinal_iff (P := P) β.val).mp β.ordinal).toOrdinal
  exact (boundedStage_eval φ c.val a.val θ).mpr ⟨α,bounds _ β.val.property α.ordinal,
    true_in_mapped_set inc φ ((TransitiveClass.transitive_iff c).mpr cTrans) β hβ⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
