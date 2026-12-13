module
public import OpenTuring.SetTheory.Coding.TruthOperations

@[expose] public section

open OpenTuring.OmegaInterpretation
namespace OpenTuring.SetTheory.Coding.SetAssignments

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

def GeneratedComparison (d j : V) : Prop :=
  j ∈ assignments d ∧ ∃ e ∈ assignments d, (∀ x ∈ d, At E e x x) ∧
    ∀ R ∈ generated d (assignments d), e ∈ R → j ∈ R

theorem generatedComparison_iff_identity (d j : V) :
    GeneratedComparison d j ↔ j ∈ assignments d ∧
      ∀ R ∈ generated d (assignments d), identity d ∈ R → j ∈ R := by
  constructor
  · rintro ⟨inside, e, eInside, diagonal, compare⟩
    refine ⟨inside, fun R hR hId => compare R hR ?_⟩
    have values (x : V) (hx : x ∈ d) (y : V) : At E (identity d) x y ↔ At E e x y := by
      rw [diagonal_at]
      refine ⟨fun ⟨_, eq⟩ => eq.symm ▸ diagonal x hx, fun read => ⟨hx, ?_⟩⟩
      obtain ⟨u, _, same⟩ := ((mem_universe d e).mp eInside).2 ⟨x, hx⟩
      exact (same y read).trans (same x (diagonal x hx)).symm
    exact (generated_respects_values hR (identity_mem_universe d) eInside values).mp hId
  · rintro ⟨inside, compares⟩
    exact ⟨inside, identity d, identity_mem_universe d,
      fun x hx => (diagonal_at d x x).mpr ⟨hx, rfl⟩, compares⟩

end OpenTuring.SetTheory.Coding.SetAssignments
