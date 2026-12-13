module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.FiniteHull
public import OpenTuring.Theory.I0.Iteration.InverseReflection.FrozenAgreement
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Peak
public import OpenTuring.Theory.I0.Iteration.InverseReflection.TailSupply

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage relativeConstructibleStage_defines stage_mem_definable stage_successor stage_zero_of_transitive stages_subset stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary codedElementaryDef codedElementary_defines)

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Classes (relativeConstructibleStageDef)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration OpenTuring.FirstOrder.MembershipFragment
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Ordinary set data retained when compactness realizes all the standard
stage axioms. The peak graph agrees with the original lower seed on the
whole carrier and fixes all preceding stage domains. -/
@[expose] def ReserveRecord (C a θ seed h p g : V) : Prop :=
  let d := relativeConstructibleStage C p
  Seq h ∧ lh h = (ω : V) ∧ znth h 0 = a ∧ p ∈ θ ∧ C ∈ d ∧ g ∈ d ^ d ∧ CodedElementary d g ∧
    value g C = C ∧ (∀ x ∈ C, value g x = carrierLift (⋃ˢ C) seed x) ∧
    ∀ n ∈ (ω : V), let i := znth h n; let S := relativeConstructibleStage C i
      i ∈ p ∧ NextChart C i (znth h (SetTheory.succ n)) ∧ S ∈ d ∧ value g S = S

private def reserveRecordDef : SetTheorySemisentence 7 :=
  “C a θ seed h p g. ∃ d N z w, !relativeConstructibleStageDef d C p ∧ !isω N ∧ !isEmpty z ∧ !sUnion.dfn w C ∧
    !seq.dfn h ∧ !lh.dfn N h ∧ !znth.dfn a h z ∧ p ∈ θ ∧ C ∈ d ∧ !OpenTuring.SetTheory.Graphs.functionGraph g d d ∧
    !codedElementaryDef d g ∧ !value.dfn C g C ∧ (∀ x ∈ C, ∃ y, !value.dfn y g x ∧ !carrierLiftDef y w seed x) ∧
    ∀ n ∈ N, ∃ i S m k, !znth.dfn i h n ∧ !relativeConstructibleStageDef S C i ∧ !succ.dfn m n ∧ !znth.dfn k h m ∧
      i ∈ p ∧ !nextChartDef C i k ∧ S ∈ d ∧ !value.dfn S g S”

private theorem reserveRecord_defines : Defined (fun v : Fin 7 → V => ReserveRecord (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) reserveRecordDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  exact .mk fun v => by simp [reserveRecordDef,ReserveRecord,relativeConstructibleStage_defines.iff,ω.defined.iff,empty.iff,sUnion.defined.iff,
    seq.defined.iff,lh.defined.iff,znth.defined.iff,OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,codedElementary_defines.iff,value.defined.iff,
    carrierLift_defines.iff,succ.defined.iff,nextChart_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,zero_def,eq_comm]

private def packedRecordDef : SetTheorySemisentence 5 :=
  “t C a θ seed. ∃ h v p g, !kpair.dfn t h v ∧ !kpair.dfn v p g ∧ !reserveRecordDef C a θ seed h p g”

private theorem packedRecord_eval (t C a θ seed : V) : packedRecordDef.Evalb ![t,C,a,θ,seed] ↔
    ∃ h p g, t = (⟨h,⟨p,g⟩ₖ⟩ₖ : V) ∧ ReserveRecord C a θ seed h p g := by
  simp [packedRecordDef,kpair.defined.iff,reserveRecord_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private def stageAxiom (σ : SetTheorySentence) : Formula 2 := rename (lower σ id Empty.elim) Fin.elim0

private def levelAxiom (σ : SetTheorySentence) : SetTheorySemisentence 2 :=
  let test := stageTestDef (stageAxiom σ)
  “t C. ∃ h v p g N, !kpair.dfn t h v ∧ !kpair.dfn v p g ∧ !isω N ∧
    (∃ a, !test C a p) ∧ ∀ n ∈ N, ∃ a k b, !znth.dfn a h n ∧ !succ.dfn k n ∧ !znth.dfn b h k ∧ !test C a b”

private theorem levelAxiom_eval (σ : SetTheorySentence) (C h p g : V) :
    (levelAxiom σ).Evalb ![(⟨h,⟨p,g⟩ₖ⟩ₖ : V),C] ↔
      (∃ a, StageTest (stageAxiom σ) C a p) ∧
      ∀ n ∈ (ω : V), StageTest (stageAxiom σ) C (znth h n) (znth h (SetTheory.succ n)) := by
  simp [levelAxiom,kpair.defined.iff,kpair_iff,ω.defined.iff,znth.defined.iff,succ.defined.iff,
    (stageTest_defines (V := V) (stageAxiom σ)).iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private def levelWithNames (σ : SetTheorySentence) : SetTheorySemisentence 6 :=
  let test := levelAxiom σ
  “t C a θ z p. !test t C”

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem levelWithNames_eval (σ : SetTheorySentence) (v : Fin 6 → V) :
    (levelWithNames σ).Evalb v ↔ (levelAxiom σ).Evalb ![v 0,v 1] := by
  simp [levelWithNames,Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

attribute [local instance] stageSetStructure

private theorem stageAxiom_model {C a o : V} {σ : SetTheorySentence}
    [Nonempty (Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C o))]
    (law : StageTest (stageAxiom σ) C a o) : (Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C o))↓[ℒₛₑₜ] ⊧ σ := by
  obtain ⟨c,b,_,_,truth⟩ := law
  rw [stageAxiom,rename_eval] at truth
  have eq : (![c,b] : Fin 2 → _) ∘ (Fin.elim0 : Fin 0 → Fin 2) = ![] := Subsingleton.elim _ _
  rw [eq] at truth
  exact (closed_eval (V := Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C o)) σ).mp truth

private theorem stageAxiom_of_conj {C a o : V} {F : List SetTheorySentence}
    (law : StageTest (conjoinAxioms 2 F) C a o) {σ : SetTheorySentence} (mem : σ ∈ F) : StageTest (stageAxiom σ) C a o := by
  obtain ⟨c,b,hc,ha,holds⟩ := law
  let S := relativeConstructibleStage C o
  letI : Nonempty (Domain (fun x y : V => x ∈ y) S) := ⟨c⟩
  have all := (conjoinAxioms_iff F ![c,b]).mp (show (conjoinAxioms 2 F).eval (· ∈ ·) ![c,b] from holds)
  refine ⟨c,b,hc,ha,?_⟩
  rw [stageAxiom,rename_eval,show (![c,b] : Fin 2 → _) ∘ (Fin.elim0 : Fin 0 → Fin 2) = ![] from Subsingleton.elim _ _]
  exact (closed_eval (V := Domain (fun x y : V => x ∈ y) S) σ).mpr (all σ mem)

private theorem finite_reserve {height κ W X U seed : V} (w : Witness height κ W X U seed)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    let z : Point := ⟨seed,w.proper⟩
    OpenTuring.SetTheory.Choice.PointedDC Point → ∀ θ a : Point, CarrierTheta C θ → a ∈ θ → a ≠ ∅ → w.classMap a = a →
    ∀ F : Finset {σ : SetTheorySentence // σ ∈ (𝗭𝗙 : SetTheory)}, ∃ h p g : Point,
      ReserveRecord C a θ z h p g ∧
      (∀ x ∈ relativeConstructibleStage C p, value g x = w.classMap x) ∧
      ∀ i ∈ F, (levelAxiom i.val).Evalb ![(⟨h,⟨p,g⟩ₖ⟩ₖ : Point),C] := by
  classical
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let z : Point := ⟨seed,w.proper⟩
  dsimp only
  intro dc θ a least small nz fixed F
  let l := F.toList.map Subtype.val
  let φ := conjoinAxioms 2 l
  have every (b : Point) (_ : b ∈ θ) (_ : b ≠ ∅) : φ.eval (· ∈ ·) ![C,b] :=
    (conjoinAxioms_iff l _).mpr fun σ hs => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs; exact Theory.models Point 𝗭𝗙 i.property
  obtain ⟨h,p,ladder,hfix,under,hp,pfixed,topLaw,g,fn,elem,reads,_⟩ := w.fixed_peak_embedding closed φ dc θ a least small nz fixed every
  let d := relativeConstructibleStage C p
  have tr : IsTransitive C := (TransitiveClass.transitive_iff C).mpr (show IsTransitive X from w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ)
  let po := (least.1.of_mem hp).toOrdinal
  have c0 : C ∈ relativeConstructibleStage C (∅ : Point) := by rw [stage_zero_of_transitive tr]; simp
  have cd : C ∈ d := stages_subset C (bot_le : (⊥ : Ordinal Point) ≤ po) C c0
  have record : ReserveRecord C a θ z h p g := by
    refine ⟨ladder.1,ladder.2.1,ladder.2.2.1,hp,cd,fn,elem,(reads C cd).trans w.classMap_carrier,
      fun x hx => (reads x ((stages_transitive C po).transitive C cd x hx)).trans (w.carrier_lift_value closed x hx),fun n hn => ?_⟩
    let t := znth h n
    have tOrd : IsOrdinal t := po.ordinal.of_mem (under n hn)
    let s := relativeConstructibleStage C t
    have inNext : s ∈ relativeConstructibleStage C tOrd.toOrdinal.succ.val :=
      (stage_successor C tOrd.toOrdinal).symm ▸ stage_mem_definable s
    have nextLe : tOrd.toOrdinal.succ ≤ po := Ordinal.subset_succ_iff.mpr (under n hn)
    have sIn := stages_subset C nextLe s inNext
    have mapped : w.classMap t = t := by
      have eq : w.classMap t = znth (w.classMap h) (w.classMap n) := SetTheoryMap.preservesFunction w.classMap_elementary znth.defined ![h,n]
      rwa [hfix,w.classMap_fixes_naturals n hn] at eq
    exact ⟨under n hn,(ladder.2.2.2 n hn).1.1,sIn,(reads s sIn).trans (fixes_constructible_stage w.classMap_elementary w.classMap_carrier mapped)⟩
  refine ⟨h,p,g,record,reads,fun i hi => ?_⟩
  have hi' : i.val ∈ l := List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩
  exact (levelAxiom_eval i.val C h p g).mpr ⟨⟨_,stageAxiom_of_conj topLaw hi'⟩,fun n hn => stageAxiom_of_conj (ladder.2.2.2 n hn).1.2 hi'⟩

attribute [local irreducible] levelAxiom levelWithNames packedRecordDef

omit [Nonempty V] in
private theorem firstTwo_axiom (σ : SetTheorySentence) (t c a θ z aux : V) :
    (levelWithNames σ).Evalb (Fin.cases (motive := fun _ => V) t (![c,a,θ,z,aux] : Fin 5 → V)) ↔ (levelAxiom σ).Evalb ![t,c] := by
  let env : Fin 6 → V := Fin.cases t ![c,a,θ,z,aux]
  have short : (![env 0,env 1] : Fin 2 → V) = ![t,c] := by funext i; fin_cases i <;> rfl
  exact (levelWithNames_eval σ env).trans (Iff.of_eq (congrArg (fun v => (levelAxiom σ).Evalb v) short))

private theorem finite_test {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (t c a θ z aux : ConstructiblePoint X)
    (F : Finset (Option {σ : SetTheorySentence // σ ∈ (𝗭𝗙 : SetTheory)}))
    (every : ∀ i ∈ Finset.eraseNone F, (levelAxiom i.val).Evalb ![t,c]) (i : {σ : SetTheorySentence // σ ∈ (𝗭𝗙 : SetTheory)})
    (hi : some i ∈ F) :
    (levelWithNames i.val).Evalb (Fin.cases (motive := fun _ => ConstructiblePoint X) t (![c,a,θ,z,aux] : Fin 5 → ConstructiblePoint X)) :=
  (firstTwo_axiom i.val t c a θ z aux).mpr (every i (Finset.mem_eraseNone.mpr hi))

private def guardedRecord (aux : SetTheorySemisentence 2) : SetTheorySemisentence 6 :=
  “t C a θ z p. !packedRecordDef t C a θ z ∧ !aux t p”

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem guardedRecord_eval (aux : SetTheorySemisentence 2) (t c a θ z par : V) :
    (guardedRecord aux).Evalb ![t,c,a,θ,z,par] ↔
      packedRecordDef.Evalb ![t,c,a,θ,z] ∧ aux.Evalb ![t,par] := by
  simp [guardedRecord,Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

attribute [local irreducible] guardedRecord

set_option maxHeartbeats 500000 in
/-- A pure membership elementary extension carries a genuine internal
reserve ladder on which *every* positive-index stage and the peak satisfy
all standard ZF axioms. Its peak map is an actual set in that extension.
No such full models are assumed to exist as sets in the original model. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.full_reserve_extension {height κ W X U seed : V} (w : Witness height κ W X U seed)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (aux : SetTheorySemisentence 2) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    let z : Point := ⟨seed,w.proper⟩
    OpenTuring.SetTheory.Choice.PointedDC Point → ∀ θ a par : Point, CarrierTheta C θ → a ∈ θ → a ≠ ∅ → w.classMap a = a →
      (∀ h p g : Point, ReserveRecord C a θ z h p g →
        (∀ x ∈ relativeConstructibleStage C p, value g x = w.classMap x) →
        aux.Evalb ![(⟨h,⟨p,g⟩ₖ⟩ₖ : Point),par]) →
      ∃ (M : Type) (str : SetStructure M) (_ : Nonempty M) (e : Point → M) (_ : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙) (h p g : M),
        (Countable Point → Countable M) ∧
        (∀ {k : Nat} (φ : Formula k) (v : Fin k → Point), φ.eval (· ∈ ·) v ↔ φ.eval (· ∈ ·) (e ∘ v)) ∧
        ReserveRecord (e C) (e a) (e θ) (e z) h p g ∧
        aux.Evalb ![(⟨h,⟨p,g⟩ₖ⟩ₖ : M),e par] ∧
        ∀ i : M, (i = p ∨ ∃ n ∈ (ω : M), i = znth h (SetTheory.succ n)) →
          let D := relativeConstructibleStage (e C) i
          ∃ live : Nonempty (Domain (fun x y : M => x ∈ y) D),
            (Domain (fun x y : M => x ∈ y) D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  classical
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let z : Point := ⟨seed,w.proper⟩
  dsimp only
  intro dc θ a par least small nz fix supply
  let Ax := {σ : SetTheorySentence // σ ∈ (𝗭𝗙 : SetTheory)}
  let tests : Option Ax → SetTheorySemisentence 6 := fun i => match i with
    | none => guardedRecord aux
    | some σ => levelWithNames σ.val
  let args : Fin 5 → Point := ![C,a,θ,z,par]
  have ready (F : Finset (Option Ax)) : ∃ t : Point, ∀ i ∈ F, (tests i).Evalb (Fin.cases t args) := by
    obtain ⟨h,p,g,record,reads,every⟩ := finite_reserve w closed dc θ a least small nz fix (Finset.eraseNone F)
    let t : Point := ⟨h,⟨p,g⟩ₖ⟩ₖ
    refine ⟨t,fun i hi => ?_⟩
    cases i with
    | none =>
      have test : Fin.cases t args = (![t,C,a,θ,z,par] : Fin 6 → Point) := by funext i; fin_cases i <;> rfl
      change (guardedRecord aux).Evalb (Fin.cases t args)
      rw [test]
      exact (guardedRecord_eval aux _ _ _ _ _ _).mpr
        ⟨(packedRecord_eval _ _ _ _ _).mpr ⟨h,p,g,rfl,record⟩,supply h p g record reads⟩
    | some σ =>
      simp only [tests]
      exact finite_test t C a θ z par F every σ hi
  obtain ⟨M,str,inh,e,t,smallM,elementary,proof⟩ := realize_set_type args tests ready
  letI : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun σ hσ => by
    have law := elementary (lower σ id Empty.elim) (![] : Fin 0 → Point)
    rw [show e ∘ (![] : Fin 0 → Point) = ![] from Subsingleton.elim _ _] at law
    exact (closed_eval σ).mp (law.mp ((closed_eval σ).mpr (Theory.models Point 𝗭𝗙 hσ)))⟩
  have env : Fin.cases t (e ∘ args) = ![t,e C,e a,e θ,e z,e par] := by funext i; fin_cases i <;> rfl
  have raw := proof none
  rw [env] at raw
  obtain ⟨recordEval,extra⟩ := (guardedRecord_eval aux _ _ _ _ _ _).mp raw
  obtain ⟨h,p,g,rfl,record⟩ := (packedRecord_eval _ _ _ _ _).mp recordEval
  have models (σ : Ax) := proof (some σ)
  refine ⟨M,str,inh,e,inferInstance,h,p,g,smallM,elementary,record,extra,fun i whereAt => ?_⟩
  have test (σ : Ax) := models σ
  have facts (σ : Ax) : (∃ a, StageTest (stageAxiom σ.val) (e C) a p) ∧
      ∀ n ∈ (ω : M), StageTest (stageAxiom σ.val) (e C) (znth h n) (znth h (SetTheory.succ n)) := by
    have names : e ∘ args = ![e C,e a,e θ,e z,e par] := by funext i; fin_cases i <;> rfl
    have item := test σ
    rw [names] at item
    exact (levelAxiom_eval σ.val (e C) h p g).mp ((firstTwo_axiom σ.val _ (e C) (e a) (e θ) (e z) (e par)).mp item)
  rcases whereAt with eq | ⟨n,hn,eq⟩
  · subst i
    letI : Nonempty (Domain (· ∈ ·) (relativeConstructibleStage (e C) p)) := ⟨⟨e C,record.2.2.2.2.1⟩⟩
    refine ⟨inferInstance,⟨fun σ hσ => ?_⟩⟩
    obtain ⟨_,sat⟩ := (facts ⟨σ,hσ⟩).1
    exact stageAxiom_model sat
  · subst i
    have next := (record.2.2.2.2.2.2.2.2.2 n hn).2.1
    letI : Nonempty (Domain (· ∈ ·) (relativeConstructibleStage (e C) (znth h (SetTheory.succ n)))) := ⟨⟨e C,next.2.2.1⟩⟩
    refine ⟨inferInstance,⟨fun σ hσ => ?_⟩⟩
    exact stageAxiom_model ((facts ⟨σ,hσ⟩).2 n hn)

/-- Extract the actual reserve coordinates and their finite locks from
the ladder, with a chart for the first positive stage in the second. -/
theorem reserve_level_sequences {C a θ seed h p g : V} (record : ReserveRecord C a θ seed h p g)
    (θOrd : IsOrdinal θ)
    (omeg : (ω : V) ∈ relativeConstructibleStage C p)
    (full : letI : Nonempty (Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C p)) := ⟨⟨ω,omeg⟩⟩;
      (Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C p))↓[ℒₛₑₜ] ⊧* 𝗭𝗙) :
    ∃ levels locks q, Seq levels ∧ lh levels = (ω : V) ∧
      q ∈ znth levels 2 ∧ q ∈ (znth levels 1) ^ C ∧ range q = znth levels 1 ∧
      ∀ n ∈ (ω : V), let d := znth levels n; let lock := znth locks n; let S := relativeConstructibleStage C p
        d = relativeConstructibleStage C (znth h n) ∧ d ∈ S ∧ value g d = d ∧ IsTransitive d ∧
        lock = range (levels ↾ n) ∧ lock ∈ S ∧ value g lock = lock ∧ lock ⊆ d ∧
        (∀ i ∈ n, znth levels i ∈ lock ∧ znth levels i ∈ d) ∧
        ∃ chart ∈ znth levels (SetTheory.succ n), chart ∈ d ^ C ∧ range chart = d := by
  let S := relativeConstructibleStage C p
  let po := (θOrd.of_mem record.2.2.2.1).toOrdinal
  have tr : IsTransitive S := stages_transitive C po
  have fn : g ∈ S ^ S := record.2.2.2.2.2.1
  have gc : CodedElementary S g := record.2.2.2.2.2.2.1
  have row := record.2.2.2.2.2.2.2.2.2
  let d (n : V) := relativeConstructibleStage C (znth h n)
  have dd : ℒₛₑₜ-function₁[V] d := by
    have := (relativeConstructibleStage_defines (V := V)).to_definable
    unfold d
    definability
  obtain ⟨levels,seq,len,reads⟩ := sequence_of_natural_function d dd
  let lock (n : V) := range (levels ↾ n)
  have dl : ℒₛₑₜ-function₁[V] lock := by unfold lock; definability
  obtain ⟨locks,_,_,readLock⟩ := sequence_of_natural_function lock dl
  have ord (i : V) (hi : i ∈ (ω : V)) : IsOrdinal (znth h i) := po.ordinal.of_mem (row i hi).1
  have grow (i : V) (hi : i ∈ (ω : V)) : znth h i ∈ znth h (SetTheory.succ i) :=
    (row i hi).2.1.2.1
  have nested {i n : V} (hn : n ∈ (ω : V)) (ink : i ∈ n) : d i ∈ d n := by
    have hi := (IsOrdinal.ω (V := V)).toIsTransitive.transitive n hn i ink
    letI : IsOrdinal i := IsOrdinal.nat hi
    letI : IsOrdinal n := IsOrdinal.nat hn
    have time : SetTheory.succ i ⊆ n := Ordinal.subset_succ_iff.mpr ink
    have earlier := cut_monotone ord grow (ω_succ_closed hi) n hn time _ (grow i hi)
    let o := (ord i hi).toOrdinal
    have le : o.succ ≤ (ord n hn).toOrdinal := Ordinal.subset_succ_iff.mpr earlier
    exact stages_subset C le _ ((stage_successor C o).symm ▸ stage_mem_definable (d i))
  have nextChart (n : V) (hn : n ∈ (ω : V)) : ∃ chart ∈ d (SetTheory.succ n), chart ∈ (d n) ^ C ∧ range chart = d n :=
    (row n hn).2.1.2.2.2.2.2
  have one : (1 : V) ∈ (ω : V) := ofNat_mem_ω 1
  have two : (2 : V) ∈ (ω : V) := ofNat_mem_ω 2
  obtain ⟨q,qIn,qFn,qOnto⟩ := nextChart 1 one
  refine ⟨levels,locks,q,seq,len,?_,?_,?_,fun n hn => ?_⟩
  · rw [reads (2 : V) two]; exact qIn
  · rw [reads (1 : V) one]; exact qFn
  · rw [reads (1 : V) one]; exact qOnto
  have facts := row n hn
  have dIn : d n ∈ S := facts.2.2.1
  have dFix : value g (d n) = d n := facts.2.2.2
  have trD := stages_transitive C (ord n hn).toOrdinal
  have earlier (i : V) (hi : i ∈ n) := (IsOrdinal.ω (V := V)).toIsTransitive.transitive n hn i hi
  have before : n ⊆ lh levels := by
    rw [len]
    exact (IsOrdinal.ω (V := V)).toIsTransitive.transitive n hn
  have fr := freeze_stage_prefix tr omeg full fn gc dIn seq hn before
    (fun i hi => by rw [reads i (earlier i hi)]; exact nested hn hi)
    (fun i hi => by rw [reads i (earlier i hi)]; exact (row i (earlier i hi)).2.2.2)
  obtain ⟨chart,inside,maps,onto⟩ := nextChart n hn
  refine ⟨reads n hn,?_,?_,?_,readLock n hn,?_,?_,?_,?_,chart,?_⟩
  · rw [reads n hn]; exact dIn
  · rw [reads n hn]; exact dFix
  · rw [reads n hn]; exact trD
  · rw [readLock n hn]; exact fr.1
  · rw [readLock n hn]; exact fr.2.1
  · rw [readLock n hn,reads n hn]; exact fr.2.2.1
  · intro i hi
    constructor
    · rw [readLock n hn]; exact fr.2.2.2 i hi
    · rw [reads _ (earlier i hi),reads n hn]; exact nested hn hi
  · rw [reads n hn,reads _ (ω_succ_closed hn)]
    exact ⟨inside,maps,onto⟩

/-- Seed a tower at reserve depth n+3. Its first two levels remain
available for the target stage and the backward chart names. -/
theorem seed_from_reserve_record {C a θ seed h p g W H orbit κ β : V}
    (record : ReserveRecord C a θ seed h p g) (θOrd : IsOrdinal θ) (trC : IsTransitive C)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (omeg : (ω : V) ∈ relativeConstructibleStage C p)
    (full : letI : Nonempty (Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C p)) := ⟨⟨ω,omeg⟩⟩;
      (Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C p))↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (old : CriticalFactor (relativeConstructibleStage C p) κ g)
    (act : FactorAction (value g) W C H orbit ∅ κ)
    (hOrd : IsOrdinal H) (closed : OpenTuring.SetTheory.Rank.SuccClosed hOrd.toOrdinal)
    (rank : W = cumulativeLevel H) (power : C = ℘ W)
    (κh : κ ∈ H) (values : ∀ i ∈ (ω : V), znth orbit i ∈ H)
    (orbitS : orbit ∈ relativeConstructibleStage C p) (βκ : β ∈ κ) :
    ∃ levels locks rows charts q, q ∈ (znth levels 1) ^ C ∧ range q = znth levels 1 ∧
      znth charts 0 = q ∧ Seq levels ∧ lh levels = (ω : V) ∧
      (∀ i ∈ (ω : V), let d := znth levels i
        d = relativeConstructibleStage C (znth h i) ∧ IsTransitive d ∧ C ∈ d ∧ d ⊆ relativeConstructibleStage C p ∧
        znth locks i = range (levels ↾ i) ∧ (∀ j ∈ i, znth levels j ∈ d) ∧
        ∃ q ∈ znth levels (SetTheory.succ i), q ∈ d ^ C ∧ range q = d) ∧
      ∀ n ∈ (ω : V),
        let i := SetTheory.succ (SetTheory.succ (SetTheory.succ n))
        let r := znth rows n
        (2 : V) ∈ i ∧ TailRootRow W C H orbit (znth locks i) (znth levels i) g κ β ∅ (kpair.π₁ r) (kpair.π₂ r) ∧
        znth charts n ∈ znth levels 2 ∧ value (kpair.π₂ r) (znth charts (SetTheory.succ n)) = znth charts n ∧
        kpair.π₁ r ∈ kpair.π₁ (znth rows (SetTheory.succ n)) := by
  obtain ⟨levels,locks,q,seq,len,qIn,qFn,qOnto,read⟩ := reserve_level_sequences record θOrd omeg full
  let depth (n : V) := SetTheory.succ (SetTheory.succ (SetTheory.succ n))
  have dn (n : V) (hn : n ∈ (ω : V)) : depth n ∈ (ω : V) := ω_succ_closed (ω_succ_closed (ω_succ_closed hn))
  have two (n : V) (hn : n ∈ (ω : V)) : (2 : V) ∈ depth n := by
    have mono (x y : V) (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) (sub : x ⊆ y) :
        SetTheory.succ x ⊆ SetTheory.succ y := by
      letI : IsOrdinal x := IsOrdinal.nat hx
      letI : IsOrdinal y := IsOrdinal.nat hy
      intro v hv
      rcases mem_succ_iff.mp hv with rfl | hv
      · exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp sub)
      · exact mem_succ_iff.mpr (.inr (sub v hv))
    have z : (0 : V) ⊆ n := by simpa only [zero_def] using empty_subset n
    have one := mono 0 n zero_mem_ω hn z
    have le : (2 : V) ⊆ SetTheory.succ (SetTheory.succ n) :=
      mono _ _ (ω_succ_closed (zero_mem_ω (V := V))) (ω_succ_closed hn) one
    letI : IsOrdinal n := IsOrdinal.nat hn
    letI : IsOrdinal (2 : V) := IsOrdinal.nat (ofNat_mem_ω 2)
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp le)
  have sd : ℒₛₑₜ-function₁[V] (fun n => znth levels (depth n)) := by unfold depth; definability
  have ld : ℒₛₑₜ-function₁[V] (fun n => znth locks (depth n)) := by unfold depth; definability
  obtain ⟨stages,_,_,stageAt⟩ := sequence_of_natural_function _ sd
  obtain ⟨shiftLocks,_,_,lockAt⟩ := sequence_of_natural_function _ ld
  let S := relativeConstructibleStage C p
  let po := (θOrd.of_mem record.2.2.2.1).toOrdinal
  have trS : IsTransitive S := stages_transitive C po
  have wC : W ∈ C := power.symm ▸ self_mem_power W
  have hC : H ∈ C := by
    rw [power,rank]
    exact mem_power_iff.mpr (OpenTuring.SetTheory.Rank.ordinal_subset_level hOrd.toOrdinal)
  have zC : (∅ : V) ∈ C := power.symm ▸ mem_power_iff.mpr (empty_subset W)
  have ct (i : V) (hi : i ∈ (ω : V)) : C ∈ znth levels i := by
    rw [(read i hi).1]
    have c0 : C ∈ relativeConstructibleStage C (0 : V) := by
      rw [zero_def,stage_zero_of_transitive trC]; simp
    have io := po.ordinal.of_mem (record.2.2.2.2.2.2.2.2.2 i hi).1
    exact stages_subset C (bot_le : (⊥ : Ordinal V) ≤ io.toOrdinal) C c0
  obtain ⟨rows,charts,start,rowsAt⟩ := seed_reserve_tower
    (stages := stages) (locks := shiftLocks) dc trS omeg full old hOrd closed rank power κh values orbitS βκ qIn
    (fun n hn => by
      dsimp only
      rw [stageAt n hn,lockAt n hn]
      let i := depth n
      have hi := dn n hn
      obtain ⟨dEq,dS,dFix,td,lEq,lS,lFix,lIn,earlier,chart,qStage,qf,qo⟩ := read i hi
      have cD := ct i hi
      have fixes (x : V) (hx : x ∈ znth locks i) : value g x = x := by
        rw [lEq] at hx
        obtain ⟨t,e⟩ := mem_range_iff.mp hx
        obtain ⟨orig,early⟩ := kpair_mem_restrict_iff.mp e
        have ht := (IsOrdinal.ω (V := V)).toIsTransitive.transitive i hi t early
        rw [← seq.znth_eq_of_mem orig]
        exact (read t ht).2.2.1
      have action : FactorAction (value g) W C H orbit (znth locks i) κ :=
        ⟨act.1,act.2.1,act.2.2.1,fixes,act.2.2.2.2⟩
      have chartS := trS.transitive _ (read _ (ω_succ_closed hi)).2.1 _ qStage
      exact ⟨dS,dFix,td,lS,lFix,lIn,(earlier 2 (two n hn)).1,td.transitive C cD W wC,cD,
        td.transitive C cD H hC,td.transitive C cD _ zC,action,chart,chartS,qf,qo⟩)
  refine ⟨levels,locks,rows,charts,q,qFn,qOnto,start,seq,len,?_,fun n hn => ?_⟩
  · intro i hi
    obtain ⟨eq,dS,_,td,lEq,_,_,_,included,chart⟩ := read i hi
    exact ⟨eq,td,ct i hi,trS.transitive _ dS,lEq,fun j hj => (included j hj).2,chart⟩
  · refine ⟨two n hn,?_⟩
    simpa only [stageAt n hn,lockAt n hn,depth] using rowsAt n hn

end OpenTuring.Theory.I0.Iteration.InverseReflection
