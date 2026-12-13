module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingShortSequences
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularLimit
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.GenericSubsetAgreement

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto subset_retraction)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined cumulativeLevel_mono mem_cumulativeLevel)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A common set of subsets of the old rank gives rank agreement
through its successor. The old hierarchy is encoded by a set-sized
table, so the induction takes place in the new model. -/
theorem _root_.OpenTuring.SetTheory.MembershipEndEmbedding.rank_eq_of_subsets (e : MembershipEndEmbedding V W) (θ : Ordinal V)
    (agree : ∀ x ⊆ e.toEmbedding (cumulativeLevel θ.val), ∃ y : V, e.toEmbedding y = x)
    (α : Ordinal V) (le : α ≤ θ.succ) :
    e.toEmbedding (cumulativeLevel α.val) = cumulativeLevel (e.toEmbedding α.val) := by
  let f := e.toEmbedding
  let D := θ.succ.succ.val
  let T := functionGraphOver D cumulativeLevel cumulativeLevel_defined
  have edge (i : V) (hi : i ∈ D) : (⟨i,cumulativeLevel i⟩ₖ : V) ∈ T :=
    (functionGraphOver_apply _ _ _ _ _).mpr ⟨hi,rfl⟩
  have fn : T ∈ range T ^ D := functionGraphOver_function _ _ _ _ fun i hi => mem_range_of_kpair_mem (edge i hi)
  letI := IsFunction.of_mem (e.map_function fn)
  have reads (i : V) (hi : i ∈ D) : value (f T) (f i) = f (cumulativeLevel i) :=
    value_of_entry ((e.edge_iff T _ _).mpr (edge i hi))
  let good (a : W) := a ∈ f D → cumulativeLevel a ⊆ value (f T) a
  have dg : ℒₛₑₜ-predicate[W] good := by
    let c := f D
    let F := f T
    letI : ℒₛₑₜ-function₁[W] cumulativeLevel := cumulativeLevel_defined
    change ℒₛₑₜ-predicate[W] (fun a => a ∈ c → cumulativeLevel a ⊆ value F a)
    definability
  have all : ∀ a : Ordinal W, good a.val := by
    apply transfinite_induction good dg
    intro a ih ha x hx
    obtain ⟨i,hi,ai⟩ := (e.mem_image_iff a.val D).mp ha
    obtain ⟨b,ba,xb⟩ := (mem_cumulativeLevel a).mp hx
    obtain ⟨v,vi,bv⟩ := (e.mem_image_iff b i).mp (ai ▸ ba)
    let j := (θ.succ.succ.ordinal.of_mem hi).toOrdinal
    let k := (j.ordinal.of_mem vi).toOrdinal
    have last : j ≤ θ.succ := by
      rcases mem_succ_iff.mp hi with eq | small
      · exact le_of_eq (Ordinal.ext eq)
      · exact le_of_lt (show j < θ.succ from small)
    have prior : k ≤ θ := by
      rcases mem_succ_iff.mp (last v vi) with eq | small
      · exact le_of_eq (Ordinal.ext eq)
      · exact le_of_lt (show k < θ from small)
    have vd : v ∈ D := θ.succ.succ.ordinal.toIsTransitive.transitive i hi v vi
    have bD : b ∈ f D := bv.symm ▸ (e.mem_iff _ _).mpr vd
    have earlier : cumulativeLevel b ⊆ value (f T) b := ih (a.ordinal.of_mem ba).toOrdinal ba bD
    have small : x ⊆ f (cumulativeLevel v) := by
      have cap := subset_trans xb earlier
      rwa [bv,reads v vd] at cap
    obtain ⟨y,rfl⟩ := agree x (subset_trans small (e.map_subset (cumulativeLevel_mono prior)))
    have yv : y ⊆ cumulativeLevel v := fun z hz => (e.mem_iff _ _).mp (small (f z) ((e.mem_iff _ _).mpr hz))
    rw [ai,reads i hi]
    exact (e.mem_iff _ _).mpr ((mem_cumulativeLevel j).mpr ⟨v,vi,yv⟩)
  have ad : α.val ∈ D := by
    rcases lt_or_eq_of_le le with less | rfl
    · exact mem_succ_iff.mpr (.inr less)
    · exact mem_succ_self _
  have back : cumulativeLevel (f α.val) ⊆ value (f T) (f α.val) :=
    all (e.map_ordinal α.val α.ordinal).toOrdinal ((e.mem_iff _ _).mpr ad)
  rw [reads α.val ad] at back
  exact SetTheory.subset_antisymm (RankForcing.map_level_subset e α) back

/-- Closure preserves every subset of a set enumerated by a short
ground clock. In the extension, retract the enumeration onto the
desired subset and use the ground representative of that sequence. -/
theorem closed_tail_preserves_subsets {Q o one X u : V} (laws : Iteration.OrderLaws Q o one)
    (G : GroundGeneric Q (Refines o)) (α : Ordinal V) (dc : HistoryChoice α.val)
    (closed : ClosedChoice.ClosedThrough Q o α) (fn : u ∈ X ^ α.val) (onto : range u = X) :
    letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
    let j := checkEmbedding laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
    ∀ z ⊆ j.toEmbedding X, ∃ a : V, j.toEmbedding a = z := by
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let j := checkEmbedding laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  dsimp only
  intro z sub
  by_cases empty : z = ∅
  · exact ⟨∅,j.map_empty.trans empty.symm⟩
  obtain ⟨r,rf,ro⟩ := subset_retraction sub (ne_empty_iff_isNonempty.mp empty)
  have seq := compose_function (j.map_function fn) rf
  have surj := compose_onto rf (j.map_onto fn onto) ro
  have small := mem_function_of_mem_function_of_subset seq sub
  obtain ⟨a,af,eq⟩ := closed_sequence_is_ground laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2 α dc closed X _ small
  exact ⟨range a,(j.map_onto (mem_function_range_of_mem_function af) rfl).symm.trans ((congrArg range eq).trans surj)⟩

end OpenTuring.SetTheory.Forcing
