module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.SetTheory.Coding.CodedRestrictions
public import OpenTuring.SetTheory.Coding.ElementaryOrdinals
public import OpenTuring.Theory.I0.Iteration.Witness
public import OpenTuring.SetTheory.Classes.FiniteConstructibleSubsets

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class relativeConstructibleStage stages_transitive)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel_mono)

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode OpenTuring.SetTheory.Coding.SetAssignments OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Coding.SetElementarity
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

theorem common_restriction {D T M g h : V} (preserves : PreservesSatisfaction D T g)
    (transitive : IsTransitive M) (source : M ∈ D) (target : M ∈ T)
    (insideD : M ⊆ D) (insideT : M ⊆ T) (fixed : At E g M M)
    (valid : h ∈ assignments M) (restricts : ∀ x y, At E h x y → At E g x y) : CodedElementary M h := by
  refine ⟨valid, fun word wf index inside args tuple images applies => ?_⟩
  obtain ⟨relative, compiled⟩ := relativizedWord_exists word
  have natural := (wf.2.2 index inside).1
  have argsNat : lh args ∈ (ω : V) := tuple.2.1.symm ▸ natural
  have imageTuple : Tuple M images (nodeArity word index) :=
    ⟨applies.sequence, applies.length.trans tuple.2.1, applies.range_subset valid tuple.1 tuple.2.2⟩
  obtain ⟨longer, withArg⟩ := prepends_exists M args argsNat
  obtain ⟨image, withImage⟩ := prepends_exists M images (applies.length.symm ▸ argsNat)
  have lifted := withArg.tuple ⟨tuple.1, tuple.2.1, subset_trans tuple.2.2 insideD⟩ natural source
  rw [← compiled.arity inside] at lifted
  have agrees : ReadsTuple g args images := ⟨applies.sequence, applies.length, fun i hi => restricts _ _ (applies.each i hi)⟩
  have step := preserves relative (compiled.wellFormed wf) index (compiled.length.symm ▸ inside)
    longer lifted image (agrees.prepend argsNat fixed withArg withImage)
  exact (relativized_satisfaction transitive insideD source wf compiled inside tuple withArg).trans
    (step.trans (relativized_satisfaction transitive insideT target wf compiled inside imageTuple withImage).symm)

attribute [local irreducible] MapAt

private theorem carrier_transitive {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ

/-- Restrict the ultrapower map to any transitive set in the class
that the map fixes. The resulting graph preserves internally coded truth. -/
theorem Witness.restricts_fixed_transitive {height κ lower X U graph M : V}
    (w : Witness height κ lower X U graph) (inClass : RelativeConstructible X M)
    (transitive : IsTransitive M) (fixed : MapAt X U M M) :
    ∃ h, h ⊆ M ×ˢ M ∧ CodedElementary M h ∧ ∀ x ∈ M, ∀ y, At E h x y ↔ MapAt X U x y := by
  obtain ⟨a, aOrdinal, aContains⟩ := inClass
  obtain ⟨b, g, bOrdinal, _, _, map, elementary⟩ := (stage_graphs X U).mp w.stages a aOrdinal
  let D := relativeConstructibleStage X a
  let T := relativeConstructibleStage X b
  have hits (x : V) (inside : x ∈ D) : ∃ y ∈ T, At E g x y := by
    obtain ⟨y, inT, pair⟩ := exists_of_mem_function map.1 x inside
    exact ⟨y, inT, (at_iff_mem_kpair g x y).mpr pair⟩
  have imageM : At E g M M := (map.2 M aContains M).mpr fixed
  have inT : M ∈ T := (mem_of_mem_functions map.1 ((at_iff_mem_kpair g M M).mp imageM)).2
  have inDSub := (stages_transitive X aOrdinal.toOrdinal).transitive M aContains
  have inTSub := (stages_transitive X bOrdinal.toOrdinal).transitive M inT
  obtain ⟨f, acts, reflects⟩ := map.elementary elementary
  let carrier : Domain E D := ⟨M, aContains⟩
  have carrierFixed : (f carrier).val = M :=
    (map.map_unique aContains).unique (acts carrier) fixed
  let h := restrictedGraph g M
  have valid : h ∈ assignments M := by
    apply (mem_universe _ _).mpr
    constructor
    · intro p hp s hs x hx
      have product : p ∈ M ×ˢ M := (mem_sep_iff.mp hp).1
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_prod_iff.mp product
      exact ((((kpair_is_pair u v) s).mp hs).2 x hx).elim (fun eq => eq.symm ▸ hu) (fun eq => eq.symm ▸ hv)
    · intro x
      let input : Domain E D := ⟨x.val, inDSub x.val x.property⟩
      obtain ⟨y, _, value⟩ := hits x.val input.property
      have same : (f input).val = y := (map.map_unique input.property).unique
        (acts input) ((map.2 _ input.property _).mp value)
      have yIn : y ∈ M := by
        let args : Fin 2 → Domain E D := ![input, carrier]
        have first : args 0 = input := rfl
        have last : args 1 = carrier := rfl
        have reads := reflects (.mem 0 1) args
        simp only [OpenTuring.FirstOrder.MembershipFragment.Formula.eval, Function.comp_apply, first, last, domainMem] at reads
        have after := reads.mp x.property
        rwa [same, carrierFixed] at after
      refine ⟨y, (restrictedGraph_at g M _ _).mpr ⟨x.property, yIn, value⟩, fun z hz => ?_⟩
      exact (map.map_unique (inDSub x.val x.property)).unique
        ((map.2 _ (inDSub x.val x.property) _).mp ((restrictedGraph_at _ _ _ _).mp hz).2.2)
        ((map.2 _ (inDSub x.val x.property) _).mp value)
  have entryInGraph {x y : V} (entry : At E h x y) : At E g x y := ((restrictedGraph_at _ _ _ _).mp entry).2.2
  refine ⟨h, fun _ edge => (mem_sep_iff.mp edge).1,
    common_restriction elementary transitive aContains inT inDSub inTSub imageM valid
    (fun _ _ e => entryInGraph e), fun x inside y => ?_⟩
  have equivalence := map.2 x (inDSub x inside) y
  refine ⟨fun hit => equivalence.mp (entryInGraph hit), fun hit => ?_⟩
  obtain ⟨value, edge, _⟩ := ((mem_universe M h).mp valid).2 ⟨x, inside⟩
  have agrees : y = value := (map.map_unique (inDSub x inside)).unique hit
    ((map.2 x (inDSub x inside) value).mp (entryInGraph edge))
  exact agrees.symm ▸ edge

/-- An I₀ witness gives an internally elementary restriction to its
carrier. The same ultrapower relation moves the critical point there. -/
theorem Witness.restricts_carrier {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    ∃ h, CodedElementary X h ∧ κ ∈ X ∧ ¬At E h κ κ := by
  obtain ⟨h, _, elementary, restricts⟩ := w.restricts_fixed_transitive (base_in_class X)
    (carrier_transitive w) w.fixesCarrier
  have kappa : κ ∈ X := by
    rw [w.carrier]
    apply cumulativeLevel_mono (le_of_lt w.heightOrdinal.toOrdinal.lt_succ)
    exact w.lowerLevel ▸ w.moves_lower.1
  exact ⟨h, elementary, kappa, fun entry => w.movesCritical ((restricts κ kappa κ).mp entry)⟩

theorem fixes_natural_ordinals {D g : V} (transitive : IsTransitive D) (coded : CodedElementary D g) :
    ∀ n ∈ (ω : V), n ∈ D → At E g n n := by
  obtain ⟨f, map, elementary⟩ := coded.decoded_elementary
  let P (n : V) := n ∈ D → At E g n n
  have defined : ℒₛₑₜ-predicate[V] P := by
    have reads := At_definable (V := V)
    unfold P
    definability
  apply naturalNumber_induction P defined
  · intro inside
    let p : Domain E D := ⟨0, inside⟩
    have fixed := elementary_preserves_empty transitive elementary p (zero_def (V := V))
    exact (map.at_iff p 0).mpr (fixed.trans (zero_def (V := V)).symm)
  · intro n _ smaller inside
    have before := transitive.transitive (SetTheory.succ n) inside n (mem_succ_self n)
    let x : Domain E D := ⟨n, before⟩
    let p : Domain E D := ⟨SetTheory.succ n, inside⟩
    have fixed : (f x).val = n := (map.at_iff x n).mp (smaller before)
    have stepped := elementary_preserves_successor transitive elementary p x rfl
    exact (map.at_iff p _).mpr (stepped.trans (congrArg SetTheory.succ fixed))

/-- Even natural ordinals that are nonstandard in the ambient model
are fixed by the coded restriction of the I₀ map. -/
theorem Witness.critical_not_natural {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    κ ∉ (ω : V) := by
  obtain ⟨h, embedding, inside, moved⟩ := w.restricts_carrier
  exact fun natural => moved (fixes_natural_ordinals (carrier_transitive w) embedding κ natural inside)

end OpenTuring.Theory.I0.Iteration
