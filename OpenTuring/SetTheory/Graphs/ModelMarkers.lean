module
public import OpenTuring.SetTheory.Graphs.Multimap
public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.ZF.ZF

/-! A rigid marker graph on the natural numbers of an arbitrary set model. -/

@[expose] public section
namespace OpenTuring.SetTheory.Graph
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem natCast_injective : Function.Injective (fun n : Nat => (n : V)) := by
  intro m
  induction m with
  | zero =>
    intro n eq
    cases n with
    | zero => rfl
    | succ n =>
      change (0 : V) = succ (n : V) at eq
      have impossible : (n : V) ∈ (0 : V) := eq.symm ▸ mem_succ_self (n : V)
      simp [zero_def] at impossible
  | succ m ih =>
    intro n eq
    cases n with
    | zero =>
      change succ (m : V) = (0 : V) at eq
      have impossible : (m : V) ∈ (0 : V) := eq ▸ mem_succ_self (m : V)
      simp [zero_def] at impossible
    | succ n => exact congrArg Nat.succ (ih (succ_inj.mp eq))

/-- The successor ray, with one additional edge from zero to two. -/
def MarkerEdge (x y : V) : Prop := y = succ x ∨ (x = 0 ∧ y = 2)

theorem marker_loopless (x : V) : ¬MarkerEdge x x := by
  rintro (h | ⟨rfl, h⟩)
  · exact ne_succ x h
  · exact ne_of_mem (show (0 : V) ∈ 2 by simp) h

/-- The sole directed triangle fixes all three vertices without selecting
an endomorphism from a family of multivalued images. -/
theorem marker_triangle {a b c : V}
    (ab : MarkerEdge a b) (ac : MarkerEdge a c) (bc : MarkerEdge b c) :
    a = 0 ∧ b = 1 ∧ c = 2 := by
  have ha : a = 0 := by
    by_contra h
    have hb : b = succ a := ab.resolve_right fun t => h t.1
    have hc : c = succ a := ac.resolve_right fun t => h t.1
    exact marker_loopless b ((hc.trans hb.symm) ▸ bc)
  subst a
  have noBack : ¬MarkerEdge (2 : V) 1 := by
    rintro (h | ⟨h, _⟩)
    · exact mem_asymm (show (1 : V) ∈ 2 by simp)
        (h.symm ▸ mem_succ_self (2 : V))
    · exact ne_of_mem (show (0 : V) ∈ 2 by simp) h.symm
  have hb : b = 1 := by
    rcases ab with normal | ⟨_, special⟩
    · exact normal
    · subst b
      rcases ac with normal | ⟨_, special⟩
      · have normal' : c = (1 : V) := normal
        exact (noBack (normal' ▸ bc)).elim
      · exact (marker_loopless (2 : V) (special ▸ bc)).elim
  refine ⟨rfl, hb, ?_⟩
  rcases ac with normal | ⟨_, special⟩
  · exact (marker_loopless b ((normal.trans hb.symm) ▸ bc)).elim
  · exact special

/-- Every fiber of a definable total strong multimap on the marker graph is
a singleton. The induction is over the model's own omega, so this includes
its nonstandard natural numbers. -/
theorem marker_rigid {R : V → V → Prop} (definable : ℒₛₑₜ-relation R)
    (h : OpenTuring.Graph.TotalStrongMultimap (fun x : V => x ∈ (ω : V)) MarkerEdge R) :
    ∀ n ∈ (ω : V), ∀ y, R n y → y = n := by
  have triangle {a b c : V} (ha : R 0 a) (hb : R 1 b) (hc : R 2 c) :=
    marker_triangle (h.preserves (.inl rfl) ha hb)
      (h.preserves (.inr ⟨rfl, rfl⟩) ha hc) (h.preserves (.inl rfl) hb hc)
  obtain ⟨a, ha⟩ := h.total 0 zero_mem_ω
  obtain ⟨b, hb⟩ := h.total 1 one_mem_ω
  obtain ⟨c, hc⟩ := h.total 2 two_mem_ω
  apply naturalNumber_induction (fun n => ∀ y, R n y → y = n)
  · definability
  · exact fun y hy => (triangle hy hb hc).1
  · intro n hn ih y hy
    by_cases hz : n = 0
    · subst n
      exact (triangle ha hy hc).2.1
    · obtain ⟨x, hx⟩ := h.total n hn
      have same := ih x hx
      subst x
      exact (h.preserves (.inl rfl) hx hy).resolve_right fun t => hz t.1

end OpenTuring.SetTheory.Graph
