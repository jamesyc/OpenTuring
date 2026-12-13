module
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Choice.CoveredSuccessors
public import OpenTuring.SetTheory.Forcing.EvaluationGraph

public section

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Graphs
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- For the same generic filter, the induced map on the values of a
ground pool has a graph in the extension whenever equal name values
have equal images. The graph name uses no representative choices. -/
theorem NameModel.graph_of_name_map {Q order A B g : V} (N : NameModel Q order M)
    (gf : g ∈ B ^ A) (coherent : ∀ a ∈ A, ∀ b ∈ A, N.val a = N.val b → N.val (value g a) = N.val (value g b)) :
    ∃ h ∈ (N.val (B ×ˢ Q)) ^ (N.val (A ×ˢ Q)),
      ∀ a ∈ A, (⟨N.val a,N.val (value g a)⟩ₖ : M) ∈ h := by
  let code (a : V) := orderedName Q a (value g a)
  have defined : ℒₛₑₜ-function₁[V] code := by unfold code orderedName unorderedName; definability
  let h := N.val (repl code defined A ×ˢ Q)
  have entries (z : M) : z ∈ h ↔ ∃ a ∈ A, z = (⟨N.val a,N.val (value g a)⟩ₖ : M) := by
    rw [show h = N.val (repl code defined A ×ˢ Q) from rfl,N.full_name]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (repl_spec defined).mp hp
      exact ⟨a,ha,N.val_ordered _ _⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨code a,(repl_spec defined).mpr ⟨a,ha,rfl⟩,N.val_ordered _ _⟩
  have edge (a : V) (ha : a ∈ A) := (entries _).mpr ⟨a,ha,rfl⟩
  refine ⟨h,mem_function.intro (fun z hz => ?_) (fun x hx => ?_),edge⟩
  · obtain ⟨a,ha,rfl⟩ := (entries z).mp hz
    exact kpair_mem_iff.mpr ⟨(N.full_name _ _).mpr ⟨a,ha,rfl⟩,
      (N.full_name _ _).mpr ⟨_,(mem_of_mem_functions gf (function_value_entry gf ha)).2,rfl⟩⟩
  · obtain ⟨a,ha,rfl⟩ := (N.full_name _ _).mp hx
    refine ⟨_,edge a ha,fun y hy => ?_⟩
    obtain ⟨b,hb,eq⟩ := (entries _).mp hy
    obtain ⟨first,last⟩ := kpair_inj eq
    exact last.trans (coherent a ha b hb first).symm

end OpenTuring.SetTheory.Forcing
