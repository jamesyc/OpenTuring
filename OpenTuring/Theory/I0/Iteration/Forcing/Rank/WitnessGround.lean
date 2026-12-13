module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.UnforcedChoice

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.FirstOrder
open scoped OpenTuring.FirstOrder.DirectTranslation
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration InverseReflection
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

omit [Countable V] in
/-- In a ground where every subset of the carrier is constructible,
adjoin the actual restriction of the witness needed for inverse reflection.
The smaller class is then literally the class of that witness. -/
theorem witness_ground {height κ W X U graph s : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (clock : OrbitTrace height X U κ s) (all : ∀ a ⊆ X, RelativeConstructible X a) :
    letI := class_zf X
    ∃ k : V, DiagonalGround X k ∧
      (∀ x ∈ ℘ (basePoint X), At (fun a b : V => a ∈ b) k x.val (w.classMap x).val) ∧
      ∀ φ : ArithmeticSentence, letI := class_zf (extensionBase X k)
        V↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ ↔
        (ExtendedPoint X k)↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ := by
  letI := class_zf X
  let A := ConstructiblePoint X
  let C := basePoint X
  let D := ℘ C
  let γ := w.heightOrdinal.toOrdinal
  obtain ⟨k,bounds,coded,edges,moves⟩ := w.restricts_class_power
  have fn : k ∈ D.val ^ D.val := by
    refine mem_function.intro bounds (fun a ha => ?_)
    let x : A := ⟨a,class_mem D.property ha⟩
    have edge := (edges a ha (w.classMap x).val).mpr (w.classMap_at x)
    exact ⟨_,(at_iff_mem_kpair _ _ _).mp edge,fun y pair =>
      (w.classMap_value x y ((edges a ha y).mp ((at_iff_mem_kpair _ _ _).mpr pair))).symm⟩
  have read (a : A) (ha : a ∈ D) := (edges a.val ha (w.classMap a).val).mpr (w.classMap_at a)
  have tr : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  have agree (a : V) (sub : a ⊆ X) (_ : RelativeConstructible (extensionBase X k) a) := all a sub
  have chart := rank_carrier_presentation γ closed w.naturals_below_height w.carrier
  have choice := rank_constructible_pointed γ closed w.naturals_below_height w.carrier dc
  letI := class_zf (extensionBase X k)
  have rank := extension_models_rank γ w.carrier k (fun a sub => ⟨extension_contains_class tr k,fun _ => all a sub⟩)
    (extension_has_parameter X k) coded moves
  have model := ForwardConsistency.rank_model (extension_pointed_of_agreement tr
    (ForwardConsistency.graph_members_constructible fn) agree chart choice) rank
  obtain ⟨seq,len,orbit⟩ := class_orbit_of_trace w clock
  let h : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X γ⟩
  have same : succ h = (⟨γ.succ,OpenTuring.SetTheory.Classes.ordinal_in_class X γ.succ⟩ : A) := Subtype.ext (TransitiveClass.succ_val h)
  have lev : C = cumulativeLevel (succ h) := by
    rw [same]
    exact Subtype.ext (w.carrier.trans (TransitiveClass.cumulativeLevel_val γ.succ
      (w.carrier ▸ C.property) (OpenTuring.SetTheory.Classes.ordinal_in_class X) γ.succ le_rfl).symm)
  refine ⟨k,⟨tr,agree,model,fn,chart,choice,w.classMap,w.classMap_elementary,read,_,_,_,orbit,seq,lev⟩,read,?_⟩
  have omega := TransitiveClass.ContainsOmega.omega_mem (P := RelativeConstructible (extensionBase X k))
  exact fun φ => (RelativeHierarchy.arithmetic_iff (X := extensionBase X k) φ).symm

/-- Normalize an actual countable search-theory model for the forcing
construction. Both the elementary map and inverse reflection now act on
the same relative constructible class. Passing to the model generated
by its restriction preserves the source arithmetic. -/
theorem source_for_first_stage (model : V↓[ℒₛₑₜ] ⊧* OpenTuring.SetTheory.Rank.rankChoiceTheory) :
    ∃ (N : Type) (_ : Nonempty N) (structureN : SetStructure N), letI := structureN
      ∃ zf : N↓[ℒₛₑₜ] ⊧* 𝗭𝗙, letI := zf
      ∃ countable : Countable N, letI := countable
      ∃ (height κ W X U seed s : N) (w : Witness height κ W X U seed), OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal ∧
        OrbitTrace height X U κ s ∧ OpenTuring.SetTheory.Choice.PointedDC N ∧
        ∃ k : N, DiagonalGround X k ∧
          (letI := class_zf X
           ∀ x ∈ ℘ (basePoint X), At (fun a b : N => a ∈ b) k x.val (w.classMap x).val) ∧
          ∀ φ : ArithmeticSentence, letI := class_zf (extensionBase X k)
            V↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ ↔
            (ExtendedPoint X k)↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ := by
  obtain ⟨B,Y,g,d,old⟩ := normalized_source model
  letI := class_zf B
  letI := class_zf Y
  letI := class_zf (extensionBase Y g)
  let N := ExtendedPoint Y g
  let C : N := ⟨Y,extension_has_base Y g⟩
  obtain ⟨⟨γ,κ,rank,closed,_,_,proper⟩⟩ := d.proper_witness
  obtain ⟨w,v,inside,trace,sup,reads⟩ := proper
  let X := cumulativeLevel γ.succ.val
  have rankC : X = C := rank
  have clock := orbit_trace_of_rank (γ := γ) (κ := κ) w inside trace sup reads
  have dc := OpenTuring.SetTheory.Choice.models_iff_pointed.mp (d.model.models_set
    (show OpenTuring.SetTheory.Choice.pointedSentence ∈ OpenTuring.SetTheory.Rank.rankChoiceTheory from .inr (.inl rfl)))
  have all : ∀ a ⊆ X, RelativeConstructible X a := by
    rw [rankC]
    exact d.internal_subsets
  obtain ⟨k,present,edges,new⟩ := witness_ground w closed dc clock all
  refine ⟨N,inferInstance,inferInstance,inferInstance,inferInstance,_,_,_,_,_,_,v,w,closed,clock,dc,k,present,edges,?_⟩
  intro φ
  exact (old φ).trans (new φ)

end OpenTuring.SetTheory.Forcing
