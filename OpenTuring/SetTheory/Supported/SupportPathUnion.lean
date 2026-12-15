module
public import OpenTuring.SetTheory.Supported.Tokens
public import OpenTuring.SetTheory.Order.FiniteUnions
public import OpenTuring.SetTheory.Order.FiniteSetBridge

/-! The internally finite set of levels occurring in a finite token
support. This is an actual Replacement image followed by represented union. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem tokenPath_defined : ℒₛₑₜ-function₁[V] (tokenPath : V → V) := by
  unfold tokenPath
  definability

noncomputable def supportPathUnion (support : V) : V :=
  ⋃ˢ repl tokenPath tokenPath_defined support

theorem supportPathUnion_defined : ℒₛₑₜ-function₁[V] (supportPathUnion : V → V) := by
  let _ := tokenPath_defined (V := V)
  unfold supportPathUnion
  definability

theorem mem_supportPathUnion {support marker : V} :
    marker ∈ supportPathUnion support ↔ ∃ token ∈ support, marker ∈ tokenPath token := by
  rw [supportPathUnion,mem_sUnion_iff]
  constructor
  · rintro ⟨path,member,inside⟩
    obtain ⟨token,present,rfl⟩ := (repl_spec tokenPath_defined).mp member
    exact ⟨token,present,inside⟩
  · rintro ⟨token,present,inside⟩
    exact ⟨tokenPath token,(repl_spec tokenPath_defined).mpr ⟨token,present,rfl⟩,inside⟩

theorem supportPathUnion_finite {pool height support : V} (finite : InternallyFinite support)
    (typed : ∀ token ∈ support, TokenAt pool height token) :
    InternallyFinite (supportPathUnion support) := by
  apply (finite.image tokenPath tokenPath_defined).sUnion
  intro path member
  obtain ⟨token,present,rfl⟩ := (repl_spec tokenPath_defined).mp member
  exact (typed token present).path.1.1

theorem marker_absent_iff {support marker : V} :
    marker ∉ supportPathUnion support ↔ ∀ token ∈ support, marker ∉ tokenPath token := by
  rw [mem_supportPathUnion]
  exact not_exists.trans (forall_congr' fun _ => not_and)

end OpenTuring.SetTheory.Supported
