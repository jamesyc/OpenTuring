module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankNames

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined mem_cumulativeLevel)
open OpenTuring.SetTheory.Graphs FFL.FirstOrder.SetTheory.Replacement
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def nameStep (Q h : V) : V :=
  ⋃ˢ repl (fun U : V => ℘ (U ×ˢ Q)) (by definability) (range h)

private theorem step_defined (Q : V) : ℒₛₑₜ-function₁[V] (nameStep Q) := by unfold nameStep; definability

/-- Ground set of names constructed at the indicated ordinal. -/
noncomputable def rankNames (Q a : V) : V := transfiniteRec (nameStep Q) (step_defined Q) a

theorem rankNames_defined (Q : V) : ℒₛₑₜ-function₁[V] (rankNames Q) := transfiniteRec_definable (step_defined Q)

theorem mem_rankNames {Q z : V} (α : Ordinal V) :
    z ∈ rankNames Q α.val ↔ ∃ β ∈ α.val, z ⊆ rankNames Q β ×ˢ Q := by
  unfold rankNames
  rw [transfiniteRec_spec (nameStep Q) (step_defined Q) α]
  unfold nameStep
  simp only [mem_sUnion_iff,repl_spec,mem_range_iff]
  constructor
  · rintro ⟨w,⟨r,⟨u,b,hb,eq⟩,rfl⟩,hz⟩
    rw [(kpair_inj eq).2] at hz
    exact ⟨b,hb,mem_power_iff.mp hz⟩
  · rintro ⟨b,hb,hz⟩
    exact ⟨_,⟨_,⟨b,b,hb,rfl⟩,rfl⟩,mem_power_iff.mpr hz⟩

/-- The values of the ground hierarchy of names are exactly the
corresponding full cumulative level of the extension. Induction runs
inside the extension over a checked set-sized table of ground names. -/
theorem rankNames_value {Q order one : V}
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
    (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
    (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one) (α : Ordinal V) :
    letI := generic_extension_zf trans G refl topIn top
    (genericNameModel trans G refl).val (rankNames Q α.val ×ˢ Q) = cumulativeLevel (check trans G refl one α.val) := by
  letI := generic_extension_zf trans G refl topIn top
  let N := genericNameModel trans G refl
  let j := checkEmbedding trans G refl topIn top
  let f := j.toEmbedding
  let M := GenericExtension trans G refl
  let A := α.succ.val
  let U (i : V) := rankNames Q i ×ˢ Q
  have defU : ℒₛₑₜ-function₁[V] U := by
    have := rankNames_defined Q
    unfold U
    definability
  let g := functionGraphOver A U defU
  have atG (i : V) (hi : i ∈ A) : (⟨i,U i⟩ₖ : V) ∈ g := (functionGraphOver_apply _ _ _ _ _).mpr ⟨hi,rfl⟩
  have gf : g ∈ range g ^ A := functionGraphOver_function _ _ _ _ fun i hi => mem_range_of_kpair_mem (atG i hi)
  letI := IsFunction.of_mem (j.map_function gf)
  obtain ⟨F,filter⟩ := generic_filter_set trans G refl one
  have read (i : V) (hi : i ∈ A) : nameValue F (value (f g) (f i)) = N.val (U i) := by
    rw [value_of_entry ((j.edge_iff g _ _).mpr (atG i hi))]
    exact nameValue_generic trans G refl topIn top filter _
  let P (d : M) := d ∈ f A → nameValue F (value (f g) d) = cumulativeLevel d
  have defP : ℒₛₑₜ-predicate[M] P := by
    have := nameValue_definable F
    have := cumulativeLevel_defined (V := M)
    unfold P
    definability
  letI : IsNonempty Q := ⟨one,topIn⟩
  have all : ∀ d : Ordinal M, P d.val := by
    apply transfinite_induction P defP
    intro d earlier hd
    obtain ⟨a,ha,eq⟩ := (j.mem_image_iff d.val A).mp hd
    let β := (α.succ.ordinal.of_mem ha).toOrdinal
    have prev (b : V) (hb : b ∈ a) : N.val (U b) = cumulativeLevel (f b) := by
      let τ := (j.map_ordinal b (β.ordinal.of_mem hb)).toOrdinal
      have low : τ < d := (congrArg (fun z : M => f b ∈ z) eq).mpr ((j.mem_iff _ _).mpr hb)
      have bound := α.succ.ordinal.toIsTransitive.transitive a ha b hb
      exact (read b bound).symm.trans (earlier τ low ((j.mem_iff _ _).mpr bound))
    change nameValue F (value (f g) d.val) = cumulativeLevel d.val
    rw [eq,read a ha]
    apply mem_ext_iff.mpr
    intro z
    have split : z ∈ cumulativeLevel (f a) ↔ ∃ b ∈ a, z ⊆ cumulativeLevel (f b) := by
      apply (mem_cumulativeLevel (j.map_ordinal a β.ordinal).toOrdinal).trans
      constructor
      · rintro ⟨k,hk,sub⟩
        obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff k a).mp hk
        exact ⟨b,hb,sub⟩
      · rintro ⟨b,hb,sub⟩
        exact ⟨_,(j.mem_iff _ _).mpr hb,sub⟩
    rw [split]
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := (N.full_name _ z).mp hz
      obtain ⟨b,hb,sub⟩ := (mem_rankNames β).mp hx
      refine ⟨b,hb,(prev b hb) ▸ ?_⟩
      intro y hy
      obtain ⟨v,p,hit,_,rfl⟩ := (N.members y x).mp hy
      exact (N.full_name _ _).mpr ⟨v,(kpair_mem_iff.mp (sub _ hit)).1,rfl⟩
    · rintro ⟨b,hb,sub⟩
      obtain ⟨x,hx,val⟩ := N.subset_name (fun _ _ => mem_ext_iff.mpr) (U b) z (fun y hy => (prev b hb).symm ▸ sub _ hy)
      have bounded : x ⊆ rankNames Q b ×ˢ Q := by simpa only [U,domain_prod,mem_power_iff] using hx
      exact (N.full_name _ z).mpr ⟨x,(mem_rankNames β).mpr ⟨b,hb,bounded⟩,val⟩
  have hi : α.val ∈ A := α.lt_succ
  exact (read _ hi).symm.trans (all (j.map_ordinal α.val α.ordinal).toOrdinal ((j.mem_iff _ _).mpr hi))

end OpenTuring.SetTheory.Forcing.RankForcing
