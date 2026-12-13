module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.SetTheory.Classes.Coded.SatisfactionAbsoluteness
public import OpenTuring.Theory.I0.Iteration.IterationDomains

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage stage_in_class)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint RelativeStage includeStage class_set_stage TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (At Domain)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)

open OpenTuring.SetTheory.Rank (cumulativeLevel_mono)
open OpenTuring.FirstOrder.MembershipFragment (lower toFormula toFormula_eval)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {height κ W X U graph : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X
local notation "E" => (fun (a b : V) => a ∈ b)
local notation "Rel" => (fun (a b : Point) => a ∈ b)

attribute [local irreducible] MapAt

noncomputable def Witness.nextClassMap (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (a : Point) : Point :=
  Classical.choose (w.next_value_exists closed a)

theorem Witness.nextClassMap_at (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (a : Point) :
    NextMapAt X U a.val (w.nextClassMap closed a).val :=
  Classical.choose_spec (w.next_value_exists closed a)

theorem Witness.nextClassMap_value (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (a : Point) {b : V}
    (atB : NextMapAt X U a.val b) : b = (w.nextClassMap closed a).val :=
  w.next_value_unique closed atB (w.nextClassMap_at closed a)

theorem Witness.nextClassMap_carrier (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    w.nextClassMap closed (basePoint X) = basePoint X := by
  have mapped : NextMapAt X U (basePoint X).val (basePoint X).val := by
    simpa only [w.classMap_carrier] using w.next_value_commutes closed (basePoint X)
  exact Subtype.ext (w.nextClassMap_value closed (basePoint X) mapped).symm

theorem Witness.nextClassMap_cofinal (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (y : Point) :
    ∃ x : Point, y ∈ w.nextClassMap closed x := by
  obtain ⟨a, inA⟩ := w.classMap_cofinal y
  obtain ⟨b, inB⟩ := w.classMap_cofinal a
  let j := w.classMap
  let x := ⋃ˢ b
  have mapped (z : Point) : j (⋃ˢ z) = ⋃ˢ (j z) :=
    SetTheoryMap.preservesFunction w.classMap_elementary sUnion.defined ![z]
  have membership := w.classMap_elementary (.mem 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2)
    (![a, j b] : Fin 2 → Point)
  change a ∈ j b ↔ j a ∈ j (j b) at membership
  have atLimit : y ∈ ⋃ˢ (j (j b)) := mem_sUnion_iff.mpr ⟨j a, membership.mp inB, inA⟩
  have same : j (j x) = w.nextClassMap closed (j x) :=
    Subtype.ext (w.nextClassMap_value closed (j x) (w.next_value_commutes closed x))
  refine ⟨j x, ?_⟩
  rw [← same, show j x = ⋃ˢ (j b) from mapped b, mapped (j b)]
  exact atLimit

/-- For bounded formulas choose one image domain containing all
arguments. Moving its restriction transfers truth between transitive
stages, where bounded truth agrees with the full class. -/
theorem Witness.nextClassMap_preserves_bounded (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    {n : Nat} {φ : SetTheorySemisentence n} (bounded : ℬ[∈, ℒₛₑₜ].Closure φ) (v : Fin n → Point) :
    φ.Evalb v ↔ φ.Evalb (w.nextClassMap closed ∘ v) := by
  let γ := w.heightOrdinal.toOrdinal
  let C := basePoint X
  have naturalIn : (ω : Point) ⊆ C := by
    intro t ht
    have tNat : t.val ∈ (ω : V) := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show t.val ∈ (ω : Point).val from ht)
    change t.val ∈ X
    exact w.carrier.symm ▸ cumulativeLevel_mono (le_of_lt γ.lt_succ) t.val (w.naturals_below_height _ tNat)
  obtain ⟨square, paired, squareOnto⟩ := RankStage.class_carrier_square C γ closed w.naturals_below_height w.carrier
  let packet := vecToSeq v
  have packetFinite : lh packet ∈ (ω : Point) := by
    change lh (vecToSeq v) ∈ (ω : Point)
    rw [lh_vecToSeq]
    exact ofNat_mem_ω n
  obtain ⟨p, arguments⟩ := w.tuple_range_in_image_chart closed (vecToSeq_seq v) packetFinite
    naturalIn paired squareOnto
  let D := range p.graph
  let D' := w.classMap D
  have vIn (i : Fin n) : v i ∈ D' := arguments _ (mem_range_of_kpair_mem (mem_vectoSeq v i))
  obtain ⟨α, domainBound⟩ := class_set_stage (X := X) (A := D.val) fun x hx => class_mem D.property hx
  let S : Point := ⟨relativeConstructibleStage X α.val, stage_in_class X α⟩
  let T := w.classMap S
  let Y := w.classMap T
  obtain ⟨β, whole, βOrd, _, atT, wholeRestriction, wholeTruth⟩ := (stage_graphs X U).mp w.stages α.val α.ordinal
  obtain ⟨δ, _, δOrd, _, atY, _, _⟩ := (stage_graphs X U).mp w.stages β βOrd
  have tName : T.val = relativeConstructibleStage X β :=
    w.classMap_value S _ atT
  have yName : Y.val = relativeConstructibleStage X δ :=
    w.classMap_value T _ (tName.symm ▸ atY)
  have span : D.val = range p.graph.val := class_range_val p.graph
  have chartFn : p.graph.val ∈ D.val ^ X := span.symm ▸ p.total
  obtain ⟨B, g, known, original⟩ := w.covered_restriction closed p.graph.property chartFn span.symm
  let h : Point := ⟨g, known⟩
  have included : g ⊆ whole := original.subset_of_domain wholeRestriction domainBound
  have rawTruth : PreservesSatisfactionOn D.val S.val T.val g := by
    rw [tName]
    exact partial_preserves_of_inclusion wholeTruth included domainBound
  have localTruth : PreservesSatisfactionOn D S T h := class_preservesSatisfactionOn_of_ambient rawTruth
  have hFn : h ∈ T ^ D := by
    apply (class_function_iff h D T).mpr
    apply mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function original.1)
    intro x hx
    obtain ⟨u, edge⟩ := mem_range_iff.mp hx
    have inStage := (mem_of_mem_functions wholeRestriction.1 (included _ edge)).2
    exact tName.symm ▸ inStage
  have pushed := (SetTheoryMap.relation w.classMap_elementary preservesSatisfactionOn_defines ![D, S, T, h]).mp localTruth
  have qFn := w.classMap_function hFn
  have transferred : PreservesSatisfactionOn D'.val (relativeConstructibleStage X β)
      (relativeConstructibleStage X δ) (w.classMap h).val := by
    have check := (class_preservesSatisfactionOn_iff (d := T) qFn).mp pushed
    rwa [tName, yName] at check
  have inputBound : D'.val ⊆ relativeConstructibleStage X β := by
    have bound := (TransitiveClass.subset_iff D' T).mp (w.classMap_subset ((TransitiveClass.subset_iff D S).mpr domainBound))
    rwa [tName] at bound
  let args (i : Fin n) : Domain E D'.val := ⟨(v i).val, vIn i⟩
  let source (i : Fin n) : RelativeStage X βOrd.toOrdinal := ⟨(args i).val, inputBound _ (args i).property⟩
  have results (i : Fin n) : ∃ y ∈ Y, (⟨v i, y⟩ₖ : Point) ∈ w.classMap h :=
    exists_of_mem_function qFn (v i) (vIn i)
  let result (i : Fin n) : Point := Classical.choose (results i)
  let target (i : Fin n) : RelativeStage X δOrd.toOrdinal :=
    ⟨(result i).val, yName ▸ (show (result i).val ∈ Y.val from (Classical.choose_spec (results i)).1)⟩
  have atResult (i : Fin n) : At Rel (w.classMap h) (v i) (result i) :=
    (at_iff_mem_kpair _ _ _).mpr (Classical.choose_spec (results i)).2
  have edges (i : Fin n) : At E (w.classMap h).val (args i).val (target i).val :=
    (class_at_iff (w.classMap h) (v i) (result i)).mp (atResult i)
  have agrees (i : Fin n) : result i = w.nextClassMap closed (v i) := Subtype.ext
    (w.nextClassMap_value closed (v i) (w.next_on_chart p.class_function original (vIn i) (atResult i)))
  have sourceEnv : includeStage X βOrd.toOrdinal ∘ source = v :=
    funext fun _ => Subtype.ext rfl
  have targetEnv : includeStage X δOrd.toOrdinal ∘ target = w.nextClassMap closed ∘ v :=
    funext fun i => Subtype.ext (congrArg Subtype.val (agrees i))
  have preserved := formula_eval_of_coded_map_on transferred inputBound (lower φ id Empty.elim) args target edges
  have before := (bounded_stage_truth βOrd.toOrdinal bounded source).symm
  have after := bounded_stage_truth δOrd.toOrdinal bounded target
  have law := before.trans (preserved.trans after)
  rwa [sourceEnv, targetEnv] at law

theorem Witness.nextClassMap_elementary (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    Elementary Rel (w.nextClassMap closed) := by
  intro n φ v
  have preserves := CofinalElementarity.cofinal_elementary (w.nextClassMap closed)
    (w.nextClassMap_cofinal closed) (fun bounded => w.nextClassMap_preserves_bounded closed bounded) (toFormula φ) v
  exact (toFormula_eval φ v).symm.trans (preserves.trans (toFormula_eval φ (w.nextClassMap closed ∘ v)))

end OpenTuring.Theory.I0.Iteration
