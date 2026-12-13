module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.FromFamily
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Reserve
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Theta

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.FirstOrder.MembershipFragment OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Forcing OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Collapse
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)
attribute [local instance] stageSetStructure

def locatedStageDef (φ : Formula 2) : SetTheorySemisentence 2 :=
  let test := stageTestDef φ
  “C A. ∃ α, !IsOrdinal.dfn α ∧ !test C A α”

private theorem locatedStage_eval (φ : Formula 2) (C A : V) : (locatedStageDef φ).Evalb ![C,A] ↔
    ∃ α : Ordinal V, StageTest φ C A α.val := by
  simp [locatedStageDef,(stageTest_defines φ).iff,IsOrdinal.defined.iff,Matrix.comp_vecCons',Function.comp_def,
    Matrix.vec_single_eq_const,-Subtype.exists]
  exact ⟨fun ⟨x,h,r⟩ => ⟨h.toOrdinal,r⟩,fun ⟨x,r⟩ => ⟨x.val,x.ordinal,r⟩⟩

/-- Checked old stages have exactly the old members. Testing a fixed
formula on the two checked parameters is absolute in both directions. -/
theorem mapped_stage_test_iff {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (j : MembershipEndEmbedding V M) (φ : Formula 2) {C A : V} (tr : IsTransitive C) (α : Ordinal V) :
    StageTest φ (j.toEmbedding C) (j.toEmbedding A) (j.toEmbedding α.val) ↔ StageTest φ C A α.val := by
  refine ⟨?_,true_in_mapped_set j φ tr α⟩
  rw [StageTest,← OpenTuring.SetTheory.MembershipEndEmbedding.map_relative_stage j C tr α]
  let S := relativeConstructibleStage C α.val
  let e := checkSetEquiv j S
  rintro ⟨x,y,hx,hy,expr⟩
  obtain ⟨c,rfl⟩ := e.surjective x
  obtain ⟨a,rfl⟩ := e.surjective y
  have truth := Formula.eval_equiv e _ _ (checkSetEquiv_mem j S) φ ![c,a]
  have env : (e : Domain E S → _) ∘ ![c,a] = ![e c,e a] := by funext i; fin_cases i <;> rfl
  rw [env] at truth
  exact ⟨c,a,j.toEmbedding.injective hx,j.toEmbedding.injective hy,truth.mpr expr⟩

private theorem located_stage_above {T : V} (tr : IsTransitive T)
    (φ : Formula 2) (ωT : (ω : V) ∈ T) (c a : Domain E T)
    [Nonempty (Domain E T)] [full : (Domain E T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (trC : IsTransitive c.val) (holds : (locatedStageDef φ).Evalb ![c,a]) :
    ∃ α : Ordinal V, StageTest φ c.val a.val α.val := by
  let P (x : V) := x ∈ T
  letI : TransitiveClass P := ⟨fun h mem => tr.transitive _ h _ mem,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨c⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  let e : MembershipEndEmbedding (Subtype P) V :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      mem_image := fun y x => ⟨fun h => ⟨⟨y,TransitiveClass.mem x.property h⟩,h,rfl⟩,fun ⟨z,hz,e⟩ => e.symm ▸ hz⟩ }
  obtain ⟨β,hβ⟩ := (locatedStage_eval φ c a).mp holds
  let α := ((TransitiveClass.ordinal_iff (P := P) β.val).mp β.ordinal).toOrdinal
  exact ⟨α,true_in_mapped_set e φ ((TransitiveClass.transitive_iff c).mpr trC) β hβ⟩

/-- Stage-local truth can be read inside a full reserve that contains
the index and the named parameters. -/
theorem located_stage_in_reserve {T : V} (tr : IsTransitive T) (φ : Formula 2)
    (c a : Domain E T)
    [Nonempty (Domain E T)] [full : (Domain E T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (trC : IsTransitive c.val) (idx : Ordinal V) (inT : idx.val ∈ T)
    (holds : StageTest φ c.val a.val idx.val) :
    (lower (locatedStageDef φ) id Empty.elim).eval (domainMem T) ![c,a] := by
  let P (x : V) := x ∈ T
  letI : TransitiveClass P := ⟨fun h mem => tr.transitive _ h _ mem,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨c⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  let e : MembershipEndEmbedding (Subtype P) V :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      mem_image := fun y x => ⟨fun h => ⟨⟨y,TransitiveClass.mem x.property h⟩,h,rfl⟩,fun ⟨z,hz,e⟩ => e.symm ▸ hz⟩ }
  let n : Subtype P := ⟨idx.val,inT⟩
  let α := ((TransitiveClass.ordinal_iff (P := P) n).mpr idx.ordinal).toOrdinal
  have truth := (mapped_stage_test_iff e φ ((TransitiveClass.transitive_iff c).mpr trC) α).mp holds
  exact (quoted _ ![c,a]).mpr ((locatedStage_eval φ c a).mpr ⟨α,truth⟩)

/-- Reflect an assertion about some relative stage and recover the
smaller stage in the original ground. -/
theorem reflected_stage_test_from_family [Countable V] {A C D family chart γ : V}
    (small : IsTransitive A) (large : IsTransitive C) (tr : IsTransitive D) (cIn : C ∈ D)
    (omega : (ω : V) ∈ A) (γA : γ ∈ A) (γD : γ ∈ D) (chartFn : chart ∈ D ^ C) (live : IsNonempty family)
    (functions : ∀ k ∈ family, k ∈ C ^ A) (fixed : ∀ k ∈ family, value k γ = γ)
    (mem : ∀ k ∈ family, ∀ x ∈ A, ∀ y ∈ A, x ∈ y ↔ value k x ∈ value k y)
    (interpolation : PrefixInterpolation A C D family chart tr cIn)
    [Nonempty (Domain E D)] [(Domain E D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (φ : Formula 2)
    (test : (lower (locatedStageDef φ) id Empty.elim).eval (domainMem D) (![⟨C,cIn⟩,⟨γ,γD⟩] : Fin 2 → Domain E D)) :
    ∃ α : Ordinal V, StageTest φ A γ α.val := by
  refine reflect_test_from_family small large tr cIn omega γA γD chartFn live functions fixed mem interpolation
    (lower (locatedStageDef φ) id Empty.elim) test ?_
  intro M _ _ _ j ord T trT om c a cA aγ full holds
  letI : Nonempty (Domain (fun x y : M => x ∈ y) T) := ⟨c⟩
  letI : (Domain (fun x y : M => x ∈ y) T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  obtain ⟨δ,yes⟩ := located_stage_above trT φ om c a (cA.symm ▸ j.map_transitive small)
    ((quoted _ ![c,a]).mp holds)
  rw [cA,aγ] at yes
  obtain ⟨α,idx⟩ := ord δ
  rw [← idx] at yes
  exact ⟨α,(mapped_stage_test_iff j φ small α).mp yes⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
