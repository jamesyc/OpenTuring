module
public import OpenTuring.SetTheory.Order.DefaultSelection
public import OpenTuring.SetTheory.Graphs.ReverseGraph
public import Foundation.FirstOrder.SetTheory.Recursion.Seq

/-! Canonical increasing sequences for represented samples of ordinals.
The length is an internal ordinal. The enumeration is selected as an
actual set graph, and its uniqueness is proved by internal transfinite
induction, including externally nonstandard finite lengths. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order.OrdinalSample
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure Enumerates (length sample sequence : V) : Prop where
  seq : Seq sequence
  length_eq : lh sequence = length
  range_eq : range sequence = sample
  ordinals : ∀ object ∈ sample, IsOrdinal object
  increasing : ∀ i ∈ length, ∀ j ∈ length, i ∈ j ↔ znth sequence i ∈ znth sequence j

theorem enumerates_defined : ℒₛₑₜ-relation₃[V] (Enumerates : V → V → V → Prop) := by
  have formula : ℒₛₑₜ-relation₃[V] (fun length sample sequence : V =>
      Seq sequence ∧ lh sequence = length ∧ range sequence = sample ∧
        (∀ object ∈ sample, IsOrdinal object) ∧
          ∀ i ∈ length, ∀ j ∈ length, i ∈ j ↔ znth sequence i ∈ znth sequence j) := by
    definability
  exact formula.of_iff fun _ => ⟨fun h => ⟨h.seq,h.length_eq,h.range_eq,h.ordinals,h.increasing⟩,
    fun ⟨seq,length,range,ordinals,increasing⟩ => ⟨seq,length,range,ordinals,increasing⟩⟩

theorem Enumerates.entry {length sample sequence i : V} (enumeration : Enumerates length sample sequence)
    (inside : i ∈ length) : (⟨i,znth sequence i⟩ₖ : V) ∈ sequence :=
  enumeration.seq.znth (enumeration.length_eq.symm ▸ inside)

theorem Enumerates.value_mem {length sample sequence i : V} (enumeration : Enumerates length sample sequence)
    (inside : i ∈ length) : znth sequence i ∈ sample :=
  enumeration.range_eq ▸ mem_range_of_kpair_mem (enumeration.entry inside)

theorem Enumerates.preimage {length sample sequence object : V} (enumeration : Enumerates length sample sequence)
    (inside : object ∈ sample) : ∃ i ∈ length, znth sequence i = object := by
  obtain ⟨i,edge⟩ := mem_range_iff.mp (enumeration.range_eq.symm ▸ inside)
  exact ⟨i,enumeration.length_eq ▸ enumeration.seq.lt_lh_of_mem edge,enumeration.seq.znth_eq_of_mem edge⟩

theorem Enumerates.injective {length sample sequence : V} (enumeration : Enumerates length sample sequence) :
    Injective sequence := by
  intro i j object first second
  have iIn := enumeration.seq.lt_lh_of_mem first
  have jIn := enumeration.seq.lt_lh_of_mem second
  let _ := Seq.isOrdinal_of_mem_lh iIn
  let _ := Seq.isOrdinal_of_mem_lh jIn
  have firstRead := enumeration.seq.znth_eq_of_mem first
  have secondRead := enumeration.seq.znth_eq_of_mem second
  rcases IsOrdinal.mem_trichotomy i j with before | same | after
  · have impossible := (enumeration.increasing i (enumeration.length_eq ▸ iIn)
      j (enumeration.length_eq ▸ jIn)).mp before
    rw [firstRead,secondRead] at impossible
    exact (mem_irrefl object impossible).elim
  · exact same
  · have impossible := (enumeration.increasing j (enumeration.length_eq ▸ jIn)
      i (enumeration.length_eq ▸ iIn)).mp after
    rw [firstRead,secondRead] at impossible
    exact (mem_irrefl object impossible).elim

theorem Enumerates.unique {length sample first second : V}
    (one : Enumerates length sample first) (two : Enumerates length sample second) : first = second := by
  have agrees : ∀ point : Ordinal V, (point : V) ∈ length → znth first point = znth second point := by
    apply transfinite_induction (fun point : V => point ∈ length → znth first point = znth second point)
      (by definability)
    intro point earlier inside
    let _ := one.ordinals _ (one.value_mem inside)
    let _ := two.ordinals _ (two.value_mem inside)
    rcases IsOrdinal.mem_trichotomy (znth first point) (znth second point) with before | same | after
    · obtain ⟨index,indexIn,read⟩ := two.preimage (one.value_mem inside)
      have indexBefore : index ∈ (point : V) :=
        (two.increasing index indexIn point inside).mpr (read.symm ▸ before)
      have indexOrdinal := point.ordinal.of_mem indexBefore
      have sameIndex := earlier indexOrdinal.toOrdinal indexBefore indexIn
      change znth first index = znth second index at sameIndex
      have impossible := (one.increasing index indexIn point inside).mp indexBefore
      rw [sameIndex,read] at impossible
      exact (mem_irrefl _ impossible).elim
    · exact same
    · obtain ⟨index,indexIn,read⟩ := one.preimage (two.value_mem inside)
      have indexBefore : index ∈ (point : V) :=
        (one.increasing index indexIn point inside).mpr (read.symm ▸ after)
      have indexOrdinal := point.ordinal.of_mem indexBefore
      have sameIndex := earlier indexOrdinal.toOrdinal indexBefore indexIn
      change znth first index = znth second index at sameIndex
      have impossible := (two.increasing index indexIn point inside).mp indexBefore
      rw [←sameIndex,read] at impossible
      exact (mem_irrefl _ impossible).elim
  apply one.seq.lh_ext two.seq (one.length_eq.trans two.length_eq.symm)
  intro i x y firstEdge secondEdge
  have inside := one.seq.lt_lh_of_mem firstEdge
  have ordinal : IsOrdinal i := Seq.isOrdinal_of_mem_lh inside
  exact (one.seq.znth_eq_of_mem firstEdge).symm.trans
    ((agrees ordinal.toOrdinal (one.length_eq ▸ inside)).trans (two.seq.znth_eq_of_mem secondEdge))

theorem Enumerates.of_inverse_order {length sample graph : V} (ordinal : IsOrdinal length)
    (function : graph ∈ length ^ sample) (onto : range graph = length)
    (ordinals : ∀ object ∈ sample, IsOrdinal object)
    (preserves : ∀ x y i j, (⟨x,i⟩ₖ : V) ∈ graph → (⟨y,j⟩ₖ : V) ∈ graph →
      (x ∈ y ↔ i ∈ j)) : Enumerates length sample (reverseGraph graph) := by
  have injection : Injective graph := by
    intro x y i first second
    let _ := ordinals x (mem_of_mem_functions function first).1
    let _ := ordinals y (mem_of_mem_functions function second).1
    rcases IsOrdinal.mem_trichotomy x y with before | same | after
    · exact (mem_irrefl i ((preserves x y i i first second).mp before)).elim
    · exact same
    · exact (mem_irrefl i ((preserves y x i i second first).mp after)).elim
  have reversed : reverseGraph graph ∈ sample ^ length := by
    simpa only [domain_eq_of_mem_function function,onto] using reverseGraph_function injection
  have seq : Seq (reverseGraph graph) :=
    ⟨IsFunction.of_mem reversed,length,domain_eq_of_mem_function reversed,ordinal⟩
  have lengthEq := seq.lh_eq_of (domain_eq_of_mem_function reversed)
  refine ⟨seq,lengthEq,?_,ordinals,?_⟩
  · rw [range_reverseGraph,domain_eq_of_mem_function function]
  · intro i iIn j jIn
    have first := reverseGraph_entry.mp (seq.znth (lengthEq.symm ▸ iIn))
    have second := reverseGraph_entry.mp (seq.znth (lengthEq.symm ▸ jIn))
    exact (preserves _ _ _ _ first second).symm

variable (order : DefinableGlobalWellOrder V)

noncomputable def enumerate (length sample : V) : V :=
  order.select (fun context sequence => Enumerates (kpair.π₁ context) (kpair.π₂ context) sequence)
    (by let _ := enumerates_defined (V := V); definability) (⟨length,sample⟩ₖ : V)

theorem enumerate_defined : ℒₛₑₜ-function₂[V] (enumerate order) := by
  have selected := order.select_defined
    (R := fun context sequence : V => Enumerates (kpair.π₁ context) (kpair.π₂ context) sequence)
    (by let _ := enumerates_defined (V := V); definability)
  exact Language.DefinableFunction₁.comp (hF := selected) (by definability)

theorem enumerate_spec {length sample : V} (witness : ∃ sequence, Enumerates length sample sequence) :
    Enumerates length sample (enumerate order length sample) := by
  have selected := order.select_spec
    (R := fun context sequence : V => Enumerates (kpair.π₁ context) (kpair.π₂ context) sequence)
    (by let _ := enumerates_defined (V := V); definability) (⟨length,sample⟩ₖ : V)
    (by simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using witness)
  simpa only [enumerate,kpair.π₁_kpair,kpair.π₂_kpair] using selected

theorem enumerate_eq {length sample sequence : V} (enumeration : Enumerates length sample sequence) :
    enumerate order length sample = sequence :=
  (enumerate_spec order ⟨sequence,enumeration⟩).unique enumeration

end OpenTuring.SetTheory.Order.OrdinalSample
