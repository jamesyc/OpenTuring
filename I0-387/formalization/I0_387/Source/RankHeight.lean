module
public import OpenTuring.SetTheory.Rank.OrdinalCases
public import I0_387.Source.RankGraph
public import OpenTuring.SetTheory.Rank.FoundationEmbedding
public import OpenTuring.SetTheory.Coding.FormulaArguments

@[expose] public section

open OpenTuring.SetTheory.Rank (SuccClosed cumulativeLevel cumulativeLevel_mono mem_cumulativeLevel succ_or_closed)

namespace I0_387.Source

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.Coding.FormulaWords (StagePoint)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

private theorem singleton_level {x : V} {a : Ordinal V} (inside : x ∈ cumulativeLevel (a : V)) :
    ({x} : V) ∈ cumulativeLevel (a.succ : V) := by
  rw [level_succ, mem_power_iff]
  exact fun y member => (mem_singleton_iff.mp member).symm ▸ inside

private theorem double_singleton_at_limit {a : Ordinal V} (closed : SuccClosed a)
    {x : V} (inside : x ∈ cumulativeLevel (a : V)) :
    ({{x}} : V) ∈ cumulativeLevel (a : V) := by
  obtain ⟨b, below, sub⟩ := (mem_cumulativeLevel a).mp inside
  let β : Ordinal V := (IsOrdinal.of_mem below).toOrdinal
  have atB : x ∈ cumulativeLevel (β.succ : V) := by
    rw [level_succ, mem_power_iff]
    exact sub
  have smaller : β.succ.succ.succ < a := closed _ (closed _ (closed _ below))
  exact cumulativeLevel_mono (le_of_lt smaller) _ (singleton_level (singleton_level atB))

def largestFormula : SetTheorySemisentence 1 := “p. ∀ x y, y ∈ x → y ∈ p”

private theorem eval_largest {D : V} (trans : IsTransitive D) (p : StagePoint D) :
    largestFormula.Evalb ![p] ↔ ∀ x ∈ D, x ⊆ p.val := by
  simp [largestFormula, ← Semiformula.Evalb.eq_1, subset_def]
  change (∀ x ∈ D, ∀ y ∈ D, y ∈ x → y ∈ p.val) ↔ _
  exact ⟨fun h x hx y hy => h x hx y (trans.transitive x hx y hy) hy,
    fun h x hx y _ hy => h x hx y hy⟩

def PreservesLargest (D g : V) : Prop :=
  ∀ a b : StagePoint D, ⟨a.val, b.val⟩ₖ ∈ g →
    (largestFormula.Evalb ![a] ↔ largestFormula.Evalb ![b])

theorem preservesLargest_of_preservation {D g : V} (preserves : PreservesSatisfaction D D g) :
    PreservesLargest D g := by
  intro a b ax
  apply preserves.eval_iff largestFormula
  intro i
  have index : i = 0 := Subsingleton.elim _ _
  subst i
  exact ax

theorem largest_fixed {D g p : V} (trans : IsTransitive D)
    (fn : g ∈ D ^ D) (preserves : PreservesLargest D g)
    (inside : p ∈ D) (largest : ∀ x ∈ D, x ⊆ p) : ⟨p, p⟩ₖ ∈ g := by
  obtain ⟨q, qD, entry⟩ := exists_of_mem_function fn p inside
  let a : StagePoint D := ⟨p, inside⟩
  let b : StagePoint D := ⟨q, qD⟩
  have other := (eval_largest trans b).mp
    ((preserves a b entry).mp ((eval_largest trans a).mpr largest))
  have same : q = p := subset_antisymm (largest q qD) (other p inside)
  simpa only [same] using entry

/-- The high moved point in the emitted sentence fixes the shape of the
carrier to a double-successor cumulative level. -/
theorem rank_height_of_preservesLargest {D g p : V} (level : IsLevel D)
    (fn : g ∈ D ^ D) (preserves : PreservesLargest D g)
    (inside : p ∈ D) (moves : ⟨p, p⟩ₖ ∉ g) (large : high E D p) :
    ∃ γ : Ordinal V, D = cumulativeLevel (γ.succ.succ : V) := by
  obtain ⟨a, ordinal, shape⟩ := level
  let α : Ordinal V := ordinal.toOrdinal
  have notClosed : ¬SuccClosed α := by
    intro closed
    have double : ({{p}} : V) ∈ D := shape.symm ▸ double_singleton_at_limit closed (shape ▸ inside)
    exact mem_irrefl p (large {{p}} double {p} (by simp) p (by simp))
  obtain ⟨β, next⟩ := (succ_or_closed α).resolve_right notClosed
  have level' : D = cumulativeLevel (β.succ : V) := by
    change D = cumulativeLevel (α : V) at shape
    simpa only [next] using shape
  have powers : D = ℘ (cumulativeLevel (β : V)) := level'.trans (level_succ β)
  have βNotClosed : ¬SuccClosed β := by
    intro closed
    have sub : p ⊆ cumulativeLevel (β : V) := mem_power_iff.mp (powers ▸ inside)
    have contains : cumulativeLevel (β : V) ⊆ p := by
      intro x member
      have double := double_singleton_at_limit closed member
      have inDomain : ({{x}} : V) ∈ D :=
        level'.symm ▸ cumulativeLevel_mono (le_of_lt β.lt_succ) _ double
      exact large {{x}} inDomain {x} (by simp) x (by simp)
    have maximal : ∀ x ∈ D, x ⊆ p := by
      intro x hx
      rw [subset_antisymm sub contains]
      exact mem_power_iff.mp (powers ▸ hx)
    exact moves (largest_fixed (level'.symm ▸ level_transitive β.succ) fn preserves inside maximal)
  obtain ⟨γ, next'⟩ := (succ_or_closed β).resolve_right βNotClosed
  exact ⟨γ, by simpa only [next'] using level'⟩

theorem models_rank_embedding_of_preservation {D g p : V} (level : IsLevel D)
    (fn : g ∈ D ^ D) (preserves : PreservesSatisfaction D D g)
    (inside : p ∈ D) (moves : ⟨p, p⟩ₖ ∉ g) (large : high E D p) :
    V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence := by
  obtain ⟨γ, rfl⟩ := rank_height_of_preservesLargest level fn (preservesLargest_of_preservation preserves)
    inside moves large
  exact models_rank_embedding_of_function γ fn preserves ⟨p, inside, moves⟩

end I0_387.Source
