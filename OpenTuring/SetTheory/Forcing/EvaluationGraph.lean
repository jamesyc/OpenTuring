module
public import OpenTuring.SetTheory.Forcing.Extension

@[expose] public section
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

variable {Q order : V}

/-- Names for an unordered pair and a Kuratowski ordered pair. Each
child is attached to every condition, so evaluation is independent of
which particular condition of the generic filter is chosen. -/
noncomputable def unorderedName (Q a b : V) : V := ({a,b} : V) ×ˢ Q

noncomputable def orderedName (Q a b : V) : V :=
  unorderedName Q (unorderedName Q a a) (unorderedName Q a b)

variable {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (N : NameModel Q order M)

theorem NameModel.val_unordered (a b : V) : N.val (unorderedName Q a b) = ({N.val a,N.val b} : M) := by
  apply mem_ext_iff.mpr
  intro z
  rw [unorderedName,N.full_name]
  simp [eq_comm]

theorem NameModel.val_ordered (a b : V) : N.val (orderedName Q a b) = (⟨N.val a,N.val b⟩ₖ : M) := by
  simp [orderedName,N.val_unordered,kpair]

variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable {one : V} (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

/-- On each ground set of names the evaluation map has a graph in the
extension. This gives a surjection from the checked ground set onto
the set of all its values, even when different names have equal values. -/
theorem evaluation_graph_values (B : V) :
    letI := generic_extension_zf trans G refl topIn top
    let N := genericNameModel trans G refl
    ∃ g ∈ (N.val (B ×ˢ Q)) ^ (check trans G refl one B), range g = N.val (B ×ˢ Q) ∧
      ∀ a ∈ B, (⟨check trans G refl one a,N.val a⟩ₖ : GenericExtension trans G refl) ∈ g := by
  let := generic_extension_zf trans G refl topIn top
  let M := GenericExtension trans G refl
  let N := genericNameModel trans G refl
  let j := checkEmbedding trans G refl topIn top
  let code (a : V) := orderedName Q (checkName one a) a
  have d : ℒₛₑₜ-function₁[V] code := by
    let := checkName_definable (V := V) one
    unfold code orderedName unorderedName
    definability
  let g := N.val (repl code d B ×ˢ Q)
  have graph (z : M) : z ∈ g ↔ ∃ a ∈ B, z = (⟨j.toEmbedding a, N.val a⟩ₖ : M) := by
    rw [show g = N.val (repl code d B ×ˢ Q) from rfl,N.full_name]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (repl_spec d).mp hp
      exact ⟨a,ha,N.val_ordered _ _⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨code a,(repl_spec d).mpr ⟨a,ha,rfl⟩,N.val_ordered _ _⟩
  have edge (a : V) (ha : a ∈ B) : (⟨j.toEmbedding a,N.val a⟩ₖ : M) ∈ g :=
    (graph _).mpr ⟨a,ha,rfl⟩
  have fn : g ∈ (N.val (B ×ˢ Q)) ^ (j.toEmbedding B) := by
    apply mem_function.intro
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := (graph z).mp hz
      exact mem_prod_iff.mpr ⟨_,(j.mem_iff a B).mpr ha,_,(N.full_name B _).mpr ⟨a,ha,rfl⟩,rfl⟩
    · intro p hp
      obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff p B).mp hp
      refine ⟨N.val a,edge a ha,fun y hit => ?_⟩
      obtain ⟨b,_,equal⟩ := (graph _).mp hit
      obtain ⟨first,second⟩ := kpair_inj equal
      exact second.trans (congrArg N.val (j.toEmbedding.injective first).symm)
  refine ⟨g,fn,mem_ext_iff.mpr (fun y => ⟨range_subset_of_mem_function fn y, fun hy => ?_⟩),edge⟩
  obtain ⟨a,ha,rfl⟩ := (N.full_name B y).mp hy
  exact mem_range_of_kpair_mem (edge a ha)

theorem evaluation_graph (B : V) :
    letI := generic_extension_zf trans G refl topIn top
    let N := genericNameModel trans G refl
    ∃ g ∈ (N.val (B ×ˢ Q)) ^ (check trans G refl one B), range g = N.val (B ×ˢ Q) := by
  obtain ⟨g,fn,onto,_⟩ := evaluation_graph_values trans G refl topIn top B
  exact ⟨g,fn,onto⟩

end OpenTuring.SetTheory.Forcing
