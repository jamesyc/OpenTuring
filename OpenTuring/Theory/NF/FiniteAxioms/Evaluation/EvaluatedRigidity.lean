module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ReversedEvaluations

/-! Consecutive positive flags for the actual evaluated graph yield
pointwise rigidity of the actual selected set support. The internally
finite graph/set family and its common support are constructed here. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ReversedEvaluations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Supported OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.OmegaInterpretation
open SupportedWindow
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem evaluated_rigid_and_bounded {length sample placement : V}
    (enumeration : OrdinalSample.Enumerates length sample placement) (finite : length ∈ (ω : V))
    (bounded : ∀ stage ∈ sample, stage ∈ succ (top : V)) (proper : ∀ stage ∈ sample, stage ≠ 0)
    (graph object origin last : N) (room : last+3 ≤ origin+4) (peakIn : (origin+4).val ∈ length)
    (windows : ∀ index : N, index < last → Window top placement ((origin+4)-(index+4)))
    (flags : ∀ index : N, index < last → ∀ tag,
      CantorianSelectors.Context.condition ladder top tag
        (flagContext ladder top placement ((origin+4)-(index+4)) graph object))
    (absent : znth placement ((origin+4)-(last+2)).val ∉
      MarkerColors.badPaths ladder top (SupportedAlgebra.algebra ladder top) placement object.val (origin+2).val) :
    let context := MarkerColors.frameContext (SupportedAlgebra.algebra ladder top) placement object.val (origin+2).val
    FourLevelFrame.Valid ladder top context ∧
      (∀ member ∈ FourLevelFrame.members ladder top context,
        Supports (automorphisms (pool ladder top) (books ladder top) (FourLevelFrame.height context))
          (fun moving => FourLevelFrame.memberAction ladder top context moving member = member)
          (FourLevelFrame.base ladder top context)) ∧
      FourLevelFrame.members ladder top context ≤# ladder.level (succ (FourLevelFrame.height context)) := by
  obtain ⟨levels,chain,read⟩ := descending_chain_exists enumeration
    (fun stage inside => index_in_pool ladder top (bounded stage inside)) (origin+4) (last+3) room peakIn
  have countEq : indexSuccessor 3 last.val = (last+3).val := by
    simpa only [Nat.cast_ofNat] using indexSuccessor_value 3 last
  rw [←countEq] at chain read
  have chainBounded : ∀ i ∈ succ (indexSuccessor 3 last.val), znth levels i ∈ succ (top : V) := by
    intro i inside
    rw [read i inside]
    exact bounded _ (enumeration.value_mem (reversed_position_available (IsOrdinal.nat finite) peakIn i))
  have chainProper : ∀ i ∈ succ (indexSuccessor 3 last.val), znth levels i ≠ 0 := by
    intro i inside
    rw [read i inside]
    exact proper _ (enumeration.value_mem (reversed_position_available (IsOrdinal.nat finite) peakIn i))
  let objects := family ladder top placement object.val (origin+4).val 2
  let graphs := family ladder top placement graph.val (origin+4).val 0
  have objectTyped : ∀ i ∈ succ last.val, objects i ∈ value (types ladder top) (znth levels (indexSuccessor 2 i)) := by
    intro i inside
    have natural := IsTransitive.ω.mem_trans inside (ω_succ_closed (model_mem_omega last))
    have advance := indexSuccessor_mem 2 natural (ω_succ_closed (model_mem_omega last)) inside
    have available : indexSuccessor 2 i ∈ succ (indexSuccessor 3 last.val) :=
      mem_succ_iff.mpr (.inr advance)
    rw [read _ available]
    exact family_typed ladder top enumeration finite bounded proper object (origin+4) peakIn 2 i
  have graphTyped : ∀ i ∈ last.val, graphs i ∈ value (types ladder top) (znth levels i) := by
    intro i inside
    have available : i ∈ succ (indexSuccessor 3 last.val) :=
      mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr inside)))))))
    rw [read _ available]
    exact family_typed ladder top enumeration finite bounded proper graph (origin+4) peakIn 0 i
  have stepRead (i : V) (inside : i ∈ last.val) :
      let index := projectOmega i
      let base := (origin+4)-(index+4)
      (fun slot : Fin 5 => znth levels (consecutiveWindow i slot)) = (fun slot : Fin 5 => level placement base slot.val) ∧
        graphs i = evalAt ladder top placement base graph 4 ∧
        objects i = evalAt ladder top placement base object 2 ∧
        objects (succ i) = evalAt ladder top placement base object 1 := by
    have natural := IsTransitive.ω.mem_trans inside (model_mem_omega last)
    have projected := Omega.project_value_of_mem natural
    have smaller : projectOmega i < last := by
      apply (lt_iff_mem _ _).mpr
      simpa only [projected] using inside
    have stepRoom : projectOmega i+4 ≤ origin+4 := by
      apply le_trans (b := last+3) _ room
      have plus := NaturalWindows.add_on_right (Arithmetic.succ_le_iff_lt.mpr smaller) 3
      simpa only [_root_.add_assoc,show (1 : N)+3 = 4 by norm_num] using plus
    refine ⟨?_,?_,?_,?_⟩
    · funext slot
      rw [read _ (consecutiveWindow_available (model_mem_omega last) inside slot)]
      have reversed := reversed_window_position (origin+4) (projectOmega i) stepRoom slot
      rw [projected] at reversed
      rw [reversed]
      rfl
    · simpa only [projected] using family_local ladder top placement graph (origin+4) (projectOmega i) stepRoom (by decide : 0 ≤ 4)
    · simpa only [projected] using family_local ladder top placement object (origin+4) (projectOmega i) stepRoom (by decide : 2 ≤ 4)
    · change family ladder top placement object.val (origin+4).val 2 (succ i) = _
      rw [family_next]
      simpa only [projected] using family_local ladder top placement object (origin+4) (projectOmega i) stepRoom (by decide : 3 ≤ 4)
  have total : ∀ i ∈ last.val, ∀ source ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (objects i) (znth levels (indexSuccessor 3 i)),
      ∃ target ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
        (objects (succ i)) (znth levels (indexSuccessor 3 (succ i))),
        SingletonGraphEdge ladder top (fun slot => znth levels (consecutiveWindow i slot)) (graphs i) source target := by
    intro i inside
    have projected := Omega.project_value_of_mem (IsTransitive.ω.mem_trans inside (model_mem_omega last))
    have smaller : projectOmega i < last := (lt_iff_mem _ _).mpr (projected.symm ▸ inside)
    obtain ⟨stages,graphRead,objectRead,nextRead⟩ := stepRead i inside
    have sourceStage := congrFun stages (1 : Fin 5)
    have targetStage := congrFun stages (0 : Fin 5)
    change znth levels (indexSuccessor 3 i) = _ at sourceStage
    change znth levels (indexSuccessor 3 (succ i)) = _ at targetStage
    rw [stages,graphRead,objectRead,nextRead,sourceStage,targetStage]
    exact (windows (projectOmega i) smaller).flag_relation_total graph object (flags _ smaller 0)
  have unique : ∀ i ∈ last.val, ∀ first second partner,
      RestrictedSingletonGraphEdge ladder top (fun slot => znth levels (consecutiveWindow i slot))
        (graphs i) (objects i) (objects (succ i)) first partner →
      RestrictedSingletonGraphEdge ladder top (fun slot => znth levels (consecutiveWindow i slot))
        (graphs i) (objects i) (objects (succ i)) second partner → first = second := by
    intro i inside
    have projected := Omega.project_value_of_mem (IsTransitive.ω.mem_trans inside (model_mem_omega last))
    have smaller : projectOmega i < last := (lt_iff_mem _ _).mpr (projected.symm ▸ inside)
    obtain ⟨stages,graphRead,objectRead,nextRead⟩ := stepRead i inside
    rw [stages,graphRead,objectRead,nextRead]
    exact (windows (projectOmega i) smaller).flag_relation_unique graph object (flags _ smaller 2)
  have contextEq := initial_frame_context ladder top object origin chain (model_mem_omega last) read
  have terminalIn : indexSuccessor 2 last.val ∈ succ (indexSuccessor 3 last.val) :=
    mem_succ_iff.mpr (.inr (mem_succ_self _))
  have markerRead : znth levels (indexSuccessor 2 last.val) = znth placement ((origin+4)-(last+2)).val := by
    rw [read _ terminalIn,reversed_indexSuccessor]
    simp only [Nat.cast_ofNat]
  have actualAbsent : znth levels (indexSuccessor 2 last.val) ∉
      FourLevelFrame.paths ladder top (FourLevelFrame.prefixContext levels (objects 0)) := by
    rw [markerRead,contextEq]
    exact absent
  have result := consecutive_rigid_and_bounded ladder top chain (model_mem_omega last) chainBounded chainProper
    objects graphs (family_defined ladder top placement object.val (origin+4).val 2)
      (family_defined ladder top placement graph.val (origin+4).val 0) objectTyped graphTyped total unique actualAbsent
  have atThree : (3 : V) ∈ succ (indexSuccessor 3 last.val) :=
    indexSuccessor_mem 3 zero_mem_ω (ω_succ_closed (model_mem_omega last)) ((cases_mem_succ_nat (model_mem_omega last)).1)
  have prefixIncluded : succ (3 : V) ⊆ succ (indexSuccessor 3 last.val) := chain.length ▸ chain.prefix_subset atThree
  have valid := FourLevelFrame.prefixContext_valid ladder top chain atThree
    (fun i inside => chainBounded i (prefixIncluded i inside)) (fun i inside => chainProper i (prefixIncluded i inside))
    (objectTyped 0 ((cases_mem_succ_nat (model_mem_omega last)).1))
  have rigid : ∀ member ∈ FourLevelFrame.members ladder top (FourLevelFrame.prefixContext levels (objects 0)),
      Supports (automorphisms (pool ladder top) (books ladder top) (FourLevelFrame.height (FourLevelFrame.prefixContext levels (objects 0))))
        (fun moving => FourLevelFrame.memberAction ladder top (FourLevelFrame.prefixContext levels (objects 0)) moving member = member)
        (FourLevelFrame.base ladder top (FourLevelFrame.prefixContext levels (objects 0))) := by
    simpa only [FourLevelFrame.prefixContext_members ladder top chain atThree,
      FourLevelFrame.prefixContext_height ladder top chain atThree,FourLevelFrame.prefixContext_action ladder top chain atThree] using result.1
  have cardinal := valid.cardLE_of_rigid ladder top rigid
  rw [contextEq] at valid rigid cardinal
  exact ⟨valid,rigid,cardinal⟩

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ReversedEvaluations
