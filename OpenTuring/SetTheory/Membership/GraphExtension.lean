module

public import OpenTuring.SetTheory.Membership.Bisimulation

/-! Adding a fresh root to an internally well-founded relation. The sole
separation capability is removal of one named point from a represented set.
-/
@[expose] public section
namespace OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {V : Type u} {E R : V → V → Prop}

/-- A represented vertex set contains every endpoint of every graph edge. -/
def GraphSupported (E : V → V → Prop) (graph vertices : V) : Prop :=
  ∀ x y, At E graph x y → E x vertices ∧ E y vertices

theorem InternallyWellFounded.addRoot (founded : InternallyWellFounded E R)
    (remove : ∀ source point, ∃ result, ∀ x, E x result ↔ E x source ∧ x ≠ point)
    (root : V) (extra : V → Prop) (fresh : ∀ x, ¬R root x) (noLoop : ¬extra root) :
    InternallyWellFounded E (fun x y => R x y ∨ (extra x ∧ y = root)) := by
  classical
  intro source nonempty
  obtain ⟨rest, restSpec⟩ := remove source root
  by_cases others : ∃ x, E x rest
  · obtain ⟨minimal, member, least⟩ := founded rest others
    obtain ⟨inside, different⟩ := (restSpec minimal).mp member
    refine ⟨minimal, inside, ?_⟩
    intro x hx edge
    rcases edge with old | ⟨_, same⟩
    · have xDifferent : x ≠ root := by
        intro same
        exact fresh minimal (same ▸ old)
      exact least x ((restSpec x).mpr ⟨hx, xDifferent⟩) old
    · exact different same
  · obtain ⟨point, member⟩ := nonempty
    have allSame : ∀ x, E x source → x = root := by
      intro x hx
      apply Classical.byContradiction
      intro different
      exact others ⟨x, (restSpec x).mpr ⟨hx, different⟩⟩
    refine ⟨point, member, ?_⟩
    intro x hx edge
    rcases edge with old | ⟨new, _⟩
    · exact fresh point (allSame x hx ▸ old)
    · exact noLoop (allSame x hx ▸ new)

end OpenTuring.SetTheory.Membership
