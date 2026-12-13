module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingShortSequences
public import OpenTuring.Theory.I0.Iteration.InverseReflection.RootChoice
public import OpenTuring.SetTheory.Forcing.Rank.ValueMaps

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined mem_cumulativeLevel)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Enumerate the whole successor rank by ground countable sequences
of codes for the lower rank. At index n a code names the intersection
with the nth rank of a cofinal sequence. A countably closed extension
over a ground with ordinary DC has the required old sequences. -/
theorem _root_.OpenTuring.SetTheory.MembershipEndEmbedding.power_presentation (e : MembershipEndEmbedding V M) (T : V)
    (h : Ordinal M) (clock F : M)
    (indices : clock ∈ h.val ^ (ω : M)) (past : ∀ b ∈ h.val, ∃ n ∈ (ω : M), b ∈ value clock n)
    (typed : F ∈ cumulativeLevel h.val ^ e.toEmbedding T) (onto : range F = cumulativeLevel h.val)
    (dc : OpenTuring.SetTheory.Choice.PointedDC M)
    (countableSequences : ∀ s ∈ (e.toEmbedding T) ^ (e.toEmbedding (ω : V)), ∃ a ∈ T ^ (ω : V), e.toEmbedding a = s) :
    let f := e.toEmbedding
    let A := T ^ (ω : V)
    ∃ E ∈ (℘ (cumulativeLevel h.val)) ^ (f A), range E = ℘ (cumulativeLevel h.val) ∧
      ∀ a ∈ A, value E (f a) = ⋃ˢ range (compose (f a) F) := by
  let f := e.toEmbedding
  let A := T ^ (ω : V)
  let W := cumulativeLevel h.val
  let K := ℘ W
  let eval (s : M) := ⋃ˢ range (compose s F)
  have de : ℒₛₑₜ-function₁[M] eval := by
    have := (OpenTuring.SetTheory.Graphs.compose_defines (V := M)).to_definable
    unfold eval
    definability
  let E := functionGraphOver (f A) eval de
  have evalTyped (s : M) (hs : s ∈ f A) : eval s ∈ K := by
    obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff s A).mp hs
    have seq := e.map_function (show a ∈ T ^ (ω : V) from ha)
    have fn := compose_function seq typed
    apply mem_power_iff.mpr
    intro z hz
    obtain ⟨x,hx,zx⟩ := mem_sUnion_iff.mp hz
    exact (OpenTuring.SetTheory.Rank.level_transitive h).transitive x (range_subset_of_mem_function fn x hx) z zx
  have ef : E ∈ K ^ (f A) := functionGraphOver_function _ _ _ _ evalTyped
  letI := IsFunction.of_mem ef
  have read (s : M) (hs : s ∈ f A) : value E s = eval s :=
    value_of_entry ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hs,rfl⟩)
  refine ⟨E,ef,mem_ext_iff.mpr (fun z => ⟨range_subset_of_mem_function ef z,?_⟩),
    fun a ha => read (f a) ((e.mem_iff _ _).mpr ha)⟩
  intro hz
  let cut (n : M) := z ∩ cumulativeLevel (value clock n)
  have dcut : ℒₛₑₜ-function₁[M] cut := by
    letI : ℒₛₑₜ-function₁[M] cumulativeLevel := cumulativeLevel_defined
    unfold cut
    definability
  let ok (n a : M) := (⟨a,cut n⟩ₖ : M) ∈ F
  have dok : ℒₛₑₜ-relation[M] ok := DefinableRel.comp (P := Membership.mem) (DefinableFunction.const F)
    (DefinableFunction₂.comp (F := kpair) (DefinableFunction.projection 1)
      (DefinableFunction₁.comp (F := cut) (hF := dcut) (DefinableFunction.projection 0)))
  obtain ⟨v,selections⟩ := InverseReflection.choose_natural_family (F := f T) ok dok dc (fun n hn => by
    have ht := (mem_of_mem_functions indices (function_value_entry indices hn)).2
    have small : cut n ∈ W := (mem_cumulativeLevel h).mpr ⟨_,ht,fun x hx => (mem_inter_iff.mp hx).2⟩
    obtain ⟨a,edge⟩ := mem_range_iff.mp ((congrArg (fun b : M => cut n ∈ b) onto).mpr small)
    exact ⟨a,(mem_of_mem_functions typed edge).1,edge⟩)
  let pick (n : M) := znth v n
  have dp : ℒₛₑₜ-function₁[M] pick := by unfold pick; definability
  let s := functionGraphOver (ω : M) pick dp
  have sf : s ∈ (f T) ^ (ω : M) := functionGraphOver_function _ _ _ _ fun n hn => (selections n hn).1
  obtain ⟨a,ha,eq⟩ := countableSequences s (e.map_omega.symm ▸ sf)
  have sr (n : M) (hn : n ∈ (ω : M)) : (⟨n,cut n⟩ₖ : M) ∈ compose s F :=
    kpair_mem_compose_iff.mpr ⟨_,(functionGraphOver_apply _ _ _ _ _).mpr ⟨hn,rfl⟩,(selections n hn).2⟩
  have cf := compose_function sf typed
  have exactValue : eval s = z := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro xs
      obtain ⟨b,hb,xb⟩ := mem_sUnion_iff.mp xs
      obtain ⟨n,nb⟩ := mem_range_iff.mp hb
      have ni := (mem_of_mem_functions cf nb).1
      have same := IsFunction.unique (hf := IsFunction.of_mem cf) nb (sr n ni)
      exact (mem_inter_iff.mp (show x ∈ cut n from same ▸ xb)).1
    · intro xz
      obtain ⟨b,bh,sub⟩ := (mem_cumulativeLevel h).mp (mem_power_iff.mp hz x xz)
      obtain ⟨n,ni,bn⟩ := past b bh
      let r := (h.ordinal.of_mem (mem_of_mem_functions indices (function_value_entry indices ni)).2).toOrdinal
      have small : x ∈ cumulativeLevel r.val := (mem_cumulativeLevel r).mpr ⟨b,bn,sub⟩
      exact mem_sUnion_iff.mpr ⟨cut n,mem_range_of_kpair_mem (sr n ni),mem_inter_iff.mpr ⟨xz,small⟩⟩
  exact mem_range_of_kpair_mem ((functionGraphOver_apply (f A) eval de (f a) z).mpr
    ⟨(e.mem_iff _ _).mpr ha,((congrArg eval eq).trans exactValue).symm⟩)

end OpenTuring.SetTheory.Forcing
