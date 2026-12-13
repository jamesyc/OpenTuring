module
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec
public import OpenTuring.SetTheory.Choice.PointedSentence
public import OpenTuring.SetTheory.Choice.ClosedSelection
public import OpenTuring.SetTheory.Graphs.FoundationSyntax

@[expose] public section
namespace OpenTuring.SetTheory.Choice
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

private def UniqueNext (g x : V) : Prop := ∃! y, ⟨x, y⟩ₖ ∈ g

private def Step (g a x y : V) : Prop :=
  (UniqueNext g x ∧ ⟨x, y⟩ₖ ∈ g) ∨ (¬UniqueNext g x ∧ y = a)

private theorem step_unique (g a x : V) : ∃! y, Step g a x y := by
  classical
  by_cases step : UniqueNext g x
  · obtain ⟨y, edge, unique⟩ := step
    have witness : UniqueNext g x := ⟨y, edge, unique⟩
    exact ⟨y, .inl ⟨witness, edge⟩, fun z h => unique z (h.resolve_right (fun bad => bad.1 witness)).2⟩
  · simp [Step, step]

private noncomputable def next (g a x : V) : V := Classical.choose! (step_unique g a x)

private theorem next_iff (g a x y : V) : y = next g a x ↔ Step g a x y :=
  Classical.choose!_eq_iff_right (step_unique g a x)

/-- The selected graph supplies the recursive step on its domain. A default
value makes the graph total when it is used elsewhere. -/
private def blueprint : NaturalNumberRec.Blueprint 2 where
  zero := “y g a. y = a”
  succ := “y x n g a.
    ((∃! z, !OpenTuring.SetTheory.Graphs.atDef g x z) ∧ !OpenTuring.SetTheory.Graphs.atDef g x y) ∨
    (¬(∃! z, !OpenTuring.SetTheory.Graphs.atDef g x z) ∧ y = a)”

private noncomputable def iterate : NaturalNumberRec.Construction V blueprint where
  zero := fun v => v 1
  succ := fun v _ x => next (v 0) (v 1) x
  zero_defined := ⟨fun v => by simp [blueprint]⟩
  succ_defined := ⟨fun v => by simp [blueprint, next_iff, Step, UniqueNext, OpenTuring.SetTheory.Graphs.at_defines.iff]⟩

private theorem value_definable (g a : V) : ℒₛₑₜ-function₁[V] (iterate.result ![g, a]) := by
  refine ⟨Rew.embSubsts (![#0, #1, &g, &a] : Fin 4 → Semiterm ℒₛₑₜ V 2) ▹ blueprint.resultDef,
    fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have arguments : (Semiterm.val (L := ℒₛₑₜ) v id ∘
      (![#0, #1, &g, &a] : Fin 4 → Semiterm ℒₛₑₜ V 2)) = ![v 0, v 1, g, a] := by
    funext i
    have cases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases i with rfl | rfl | rfl | rfl <;> rfl
  rw [arguments]
  let args : Fin 4 → V := ![v 0, v 1, g, a]
  have params : (fun i : Fin 2 => args i.succ.succ) = ![g, a] := by
    funext i
    have small : i = 0 ∨ i = 1 := by omega
    rcases small with rfl | rfl <;> rfl
  have spec := iterate.result_defined.iff args
  change blueprint.resultDef.Evalb args ↔ args 0 = iterate.result (fun i => args i.succ.succ) (args 1) at spec
  rw [params] at spec
  exact spec

/-- Iterate the unique selected successor on the internal natural numbers.
The resulting sequence is a set in the model, even for nonstandard ω. -/
theorem pointed_of_closed_selection (closed : ClosedSelection (fun (r x y : V) => ⟨x, y⟩ₖ ∈ r)) :
    PointedDC V := by
  intro r X a confined starts serial
  obtain ⟨g, D, ⟨first, sub⟩, follows⟩ := closed r a
  have step (x : V) (inD : x ∈ D) (inX : x ∈ X) :
      next g a x ∈ D ∧ next g a x ∈ X ∧ ⟨x, next g a x⟩ₖ ∈ r := by
    have existsEdge : ∃ y, ⟨x, y⟩ₖ ∈ r := by
      obtain ⟨y, _, edge⟩ := serial x inX
      exact ⟨y, edge⟩
    obtain ⟨y, kept, edge, unique⟩ := follows x inD existsEdge
    have same : y = next g a x := (next_iff g a x y).mpr (.inl ⟨⟨y, edge, unique⟩, edge⟩)
    have inR : ⟨x, y⟩ₖ ∈ r := sub _ edge
    have atX : y ∈ X := (show x ∈ X ∧ y ∈ X by simpa using confined _ inR).2
    simpa only [← same] using (show y ∈ D ∧ y ∈ X ∧ ⟨x, y⟩ₖ ∈ r from ⟨kept, atX, inR⟩)
  let value := iterate.result ![g, a]
  have zero : value 0 = a := iterate.result_zero ![g, a]
  have succ (n : V) (hn : n ∈ (ω : V)) : value (SetTheory.succ n) = next g a (value n) :=
    iterate.result_succ ![g, a] hn
  have valueDef : ℒₛₑₜ-function₁[V] value := value_definable g a
  have inside : ∀ n ∈ (ω : V), value n ∈ D ∧ value n ∈ X := by
    apply naturalNumber_induction
    · definability
    · simpa only [zero] using And.intro first starts
    · intro n hn ih
      rw [succ n hn]
      exact ⟨(step _ ih.1 ih.2).1, (step _ ih.1 ih.2).2.1⟩
  obtain ⟨c, spec⟩ := separation_exists ((ω : V) ×ˢ X)
    (fun p => ∃ n : V, p = ⟨n, value n⟩ₖ) (by definability)
  have graph (n y : V) (hn : n ∈ (ω : V)) : ⟨n, y⟩ₖ ∈ c ↔ y = value n := by
    rw [spec]
    constructor
    · rintro ⟨_, j, eq⟩
      obtain ⟨rfl, result⟩ := kpair_iff.mp eq
      exact result
    · rintro rfl
      exact ⟨by simpa using And.intro hn (inside n hn).2, n, rfl⟩
  refine ⟨c, mem_function.intro (fun p hp => ((spec p).mp hp).1) ?_,
    (graph 0 a zero_mem_ω).mpr zero.symm, ?_⟩
  · intro n hn
    exact ⟨value n, (graph n _ hn).mpr rfl, fun y hy => (graph n y hn).mp hy⟩
  · intro n hn x y hx hy
    rw [(graph n x hn).mp hx, (graph _ y (ω_succ_closed hn)).mp hy, succ n hn]
    exact (step _ (inside n hn).1 (inside n hn).2).2.2


end OpenTuring.SetTheory.Choice
