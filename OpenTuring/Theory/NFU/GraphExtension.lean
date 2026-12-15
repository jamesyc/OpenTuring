module

public import OpenTuring.Theory.NFU.GraphTypes
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.GraphSupport
public import OpenTuring.SetTheory.Membership.FiniteOperations

/-! Extend an internally well-founded represented graph by a fresh root.
The new root represents the von Neumann successor of the old pointed type.
The construction preserves every old pointed type on the supported vertices.
-/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

theorem graph_extend_root {relation root vertices fresh enlarged : V}
    (founded : InternallyWellFounded E (At E relation))
    (supported : GraphSupported E relation vertices) (rootMember : E root vertices)
    (unused : ¬E fresh vertices) (extension : Adjoin E vertices fresh enlarged) :
    ∃ other, InternallyWellFounded E (At E other) ∧ GraphSupported E other enlarged ∧
      (∀ x, E x vertices → model.graphType relation x = model.graphType other x) ∧
      Adjoin model.GraphMembership (model.graphType relation root) (model.graphType relation root)
        (model.graphType other fresh) := by
  let extra : V → Prop := fun x => x = root ∨ At E relation x root
  let R : V → V → Prop := fun x y => At E relation x y ∨ (extra x ∧ y = fresh)
  have previous : Definable E (fun _ : Fin 2 => 0)
      (fun args => At E relation (args 0) root) :=
    (Definable.graph_parameter (types := fun _ : Fin 3 => 0) 1 0 rfl relation).fix_first root
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) :=
    (Definable.graph_parameter 0 1 rfl relation).or
      (((Definable.eq_parameter 0 root).or previous).and (Definable.eq_parameter 1 fresh))
  obtain ⟨other, _, otherSpec⟩ := model.relationGraph_exists (R := R) defined
  have lookup (x y : V) : At E other x y ↔ R x y := otherSpec.value model.pairing
  have sourceOld : ∀ x y, At E relation x y → E x vertices := fun x y h => (supported x y h).1
  have targetOld : ∀ x y, At E relation x y → E y vertices := fun x y h => (supported x y h).2
  have newSource : ∀ x, extra x → E x vertices := by
    intro x h
    rcases h with rfl | edge
    · exact rootMember
    · exact sourceOld x root edge
  have removes : ∀ source point, ∃ result, ∀ x, E x result ↔ E x source ∧ x ≠ point := by
    intro source point
    obtain ⟨result, _, spec⟩ := model.set_exists (P := fun x => E x source ∧ x ≠ point) (t := 0)
      ((Definable.mem_parameter 0 source).and (Definable.eq_parameter 0 point).not)
    exact ⟨result, spec⟩
  have foundedR : InternallyWellFounded E R := founded.addRoot removes fresh extra
    (fun x edge => unused (sourceOld fresh x edge)) (fun edge => unused (newSource fresh edge))
  have otherFounded : InternallyWellFounded E (At E other) :=
    foundedR.subrelation (fun x y edge => (lookup x y).mp edge)
  have otherSupported : GraphSupported E other enlarged := by
    intro x y edge
    rcases (lookup x y).mp edge with old | ⟨new, rfl⟩
    · exact ⟨(extension x).mpr (.inl (sourceOld x y old)),
        (extension y).mpr (.inl (targetOld x y old))⟩
    · exact ⟨(extension x).mpr (.inl (newSource x new)), (extension _).mpr (.inr rfl)⟩
  let identity : V → V → Prop := fun x y => E x vertices ∧ x = y
  obtain ⟨bridge, _, bridgeSpec⟩ := model.relationGraph_exists (R := identity)
    ((Definable.mem_parameter 0 vertices).and (Definable.eq 0 1 rfl))
  have valid : Bisimulation (At E relation) (At E other) identity := by
    rintro x y ⟨inside, rfl⟩
    constructor
    · intro a edge
      exact ⟨a, (lookup a x).mpr (.inl edge), sourceOld a x edge, rfl⟩
    · intro b edge
      rcases (lookup b x).mp edge with old | ⟨_, same⟩
      · exact ⟨b, old, sourceOld b x old, rfl⟩
      · exact (unused (same ▸ inside)).elim
  have preserved : ∀ x, E x vertices → model.graphType relation x = model.graphType other x := by
    intro x hx
    apply (model.graphType_eq_iff founded otherFounded x x).mpr
    exact ⟨bridge, valid.congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun _ _ => (bridgeSpec.value model.pairing).symm),
      (bridgeSpec.value model.pairing).mpr ⟨hx, rfl⟩⟩
  refine ⟨other, otherFounded, otherSupported, preserved, ?_⟩
  intro y
  rw [model.graphMembership_iff otherFounded fresh y]
  constructor
  · rintro ⟨x, edge, same⟩
    rcases (lookup x fresh).mp edge with old | ⟨new, _⟩
    · exact (unused (targetOld x fresh old)).elim
    · rcases new with sameRoot | old
      · subst x
        exact .inr ((preserved root rootMember).trans same).symm
      · exact .inl ((model.graphMembership_iff founded root y).mpr
          ⟨x, old, (preserved x (sourceOld x root old)).trans same⟩)
  · rintro (old | same)
    · obtain ⟨x, edge, eqType⟩ := (model.graphMembership_iff founded root y).mp old
      exact ⟨x, (lookup x fresh).mpr (.inr ⟨.inr edge, rfl⟩),
        (preserved x (sourceOld x root edge)).symm.trans eqType⟩
    · exact ⟨root, (lookup root fresh).mpr (.inr ⟨.inl rfl, rfl⟩),
        (preserved root rootMember).symm.trans same.symm⟩

end OpenTuring.Theory.NFU.SetModel
