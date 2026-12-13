module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegular
public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (definable_ordinal_selector)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order one : V}
variable (tr : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (re : ∀ p ∈ Q, Refines order p p)
variable (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

/-- Every ordinal occurring in a generic function on a checked domain
belongs to the ground range computed from domain elements and conditions. -/
theorem generic_range_cover (X : V) (θ : Ordinal V) (zero : (0 : V) ∈ θ.val)
    (f : GenericExtension tr G re)
    (ff : letI := generic_extension_zf tr G re inQ top; f ∈ (check tr G re one θ.val) ^ (check tr G re one X)) :
    letI := generic_extension_zf tr G re inQ top
    ∃ g ∈ θ.val ^ (X ×ˢ Q), range f ⊆ check tr G re one (range g) := by
  letI := generic_extension_zf tr G re inQ top
  let j := checkEmbedding tr G re inQ top
  letI := IsFunction.of_mem ff
  obtain ⟨name,equals⟩ := (Quotient.mk_surjective : Function.Surjective (Quotient.mk (nameSetoid tr G re))) f
  let positive (x p : V) := ForcesMember Q order p (checkName one x) name
  have dP : ℒₛₑₜ-relation[V] positive := check_membership_test Q order one name
  have reads (x : V) : j.toEmbedding x ∈ f ↔ ∃ p, G.holds p ∧ positive x p := by
    rw [← equals]
    change quotientMembership tr G re (Quotient.mk _ (checkName one x)) (Quotient.mk _ name) ↔ _
    rw [quotientMembership_mk]
    exact Iff.rfl
  let test (z y : V) := y ∈ θ.val ∧ positive (⟨kpair.π₁ z,y⟩ₖ : V) (kpair.π₂ z)
  have d : ℒₛₑₜ-relation[V] test :=
    (DefinableRel.comp (P := Membership.mem) (DefinableFunction.const θ.val) (DefinableFunction.projection 1)).and
      (DefinableRel.comp (P := positive) (hP := dP)
        (DefinableFunction₂.comp (F := kpair) (DefinableFunction₁.comp (hF := kpair.π₁.definable) (DefinableFunction.projection 0))
          (DefinableFunction.projection 1))
        (DefinableFunction₁.comp (hF := kpair.π₂.definable) (DefinableFunction.projection 0)))
  obtain ⟨F,dF,sel⟩ := definable_ordinal_selector test d
  have pick (z : V) : F z ∈ θ.val := by
    rcases sel z with ok | no
    · exact ok.2.1.1
    · exact no.2 ▸ zero
  let g := functionGraphOver (X ×ˢ Q) F dF
  have gg : g ∈ θ.val ^ (X ×ˢ Q) := functionGraphOver_function _ _ _ _ fun z _ => pick z
  refine ⟨g,gg,fun v hv => ?_⟩
  obtain ⟨u,entry⟩ := mem_range_iff.mp hv
  obtain ⟨y,hy,rfl⟩ := (j.mem_image v θ.val).mp (mem_of_mem_functions ff entry).2
  apply (j.mem_iff y (range g)).mpr
  obtain ⟨i,hi,rfl⟩ := (j.mem_image u X).mp (mem_of_mem_functions ff entry).1
  have checked : j.toEmbedding (⟨i,y⟩ₖ : V) ∈ f := by rw [j.map_kpair]; exact entry
  obtain ⟨p,gp,pos⟩ := (reads _).mp checked
  let z := (⟨i,p⟩ₖ : V)
  have read (v : V) : test z v ↔ v ∈ θ.val ∧ positive (⟨i,v⟩ₖ : V) p := by simp [test,z]
  have actual := ((sel z).resolve_right fun no => no.1 ⟨y,θ.ordinal.of_mem hy,(read y).mpr ⟨hy,pos⟩⟩).2.1
  have v := (read _).mp actual
  have vf := (reads _).mpr ⟨p,gp,v.2⟩
  change j.toEmbedding (⟨i,F z⟩ₖ : V) ∈ f at vf
  rw [j.map_kpair] at vf
  have eq : F z = y := j.toEmbedding.injective (IsFunction.unique vf entry)
  exact mem_range_of_kpair_mem ((functionGraphOver_apply _ F dF z y).mpr ⟨kpair_mem_iff.mpr ⟨hi,G.condition _ gp⟩,eq.symm⟩)

/-- A surjection in the extension gives a ground surjection onto the
same ordinal after adjoining the condition as one input coordinate. -/
theorem generic_surjection_bound (X : V) (θ : Ordinal V) (zero : (0 : V) ∈ θ.val)
    (surj : letI := generic_extension_zf tr G re inQ top
      ∃ f ∈ (check tr G re one θ.val) ^ (check tr G re one X), range f = check tr G re one θ.val) :
    ∃ g ∈ θ.val ^ (X ×ˢ Q), range g = θ.val := by
  letI := generic_extension_zf tr G re inQ top
  let j := checkEmbedding tr G re inQ top
  obtain ⟨f,fn,onto⟩ := surj
  obtain ⟨g,gg,cap⟩ := generic_range_cover tr G re inQ top X θ zero f fn
  rw [onto] at cap
  exact ⟨g,gg,subset_antisymm (range_subset_of_mem_function gg) fun y hy =>
    (j.mem_iff _ _).mp (cap _ ((j.mem_iff _ _).mpr hy))⟩

end OpenTuring.SetTheory.Forcing
