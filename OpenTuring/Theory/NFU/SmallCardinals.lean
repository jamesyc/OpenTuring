module
public import OpenTuring.Theory.NFU.PowerCardinals
public import OpenTuring.SetTheory.Graphs.Homogeneous.SmallCardinals

/-! The two- and three-point facts used by the finite exponential argument.
All points and maps are actual internal sets and graphs. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)
include model

omit [Nonempty V] in
theorem two_exists {x y : V} (different : x ≠ y) : ∃ a, Two E a := by
  obtain ⟨a, spec⟩ := model.pairing x y
  exact ⟨a, x, y, different, spec⟩

theorem atLeastTwo_singletons {a : V} (h : AtLeastTwo E a) : AtLeastTwo E (model.singletons a) := by
  obtain ⟨x, y, hx, hy, different⟩ := h
  refine ⟨model.singleton x, model.singleton y,
    (model.singletons_spec a _).mpr ⟨x, hx, model.singleton_spec x⟩,
    (model.singletons_spec a _).mpr ⟨y, hy, model.singleton_spec y⟩, ?_⟩
  intro same
  exact different (model.singleton_injective same)

theorem atLeastTwo_of_singletons {a : V} (h : AtLeastTwo E (model.singletons a)) : AtLeastTwo E a := by
  obtain ⟨u, v, hu, hv, different⟩ := h
  obtain ⟨x, hx, singleX⟩ := (model.singletons_spec a u).mp hu
  obtain ⟨y, hy, singleY⟩ := (model.singletons_spec a v).mp hv
  refine ⟨x, y, hx, hy, ?_⟩
  intro same
  subst y
  exact different (model.pair_unique singleX singleY)

theorem two_singletons {a : V} (h : Two E a) : Two E (model.singletons a) := by
  obtain ⟨x, y, different, pair⟩ := h
  refine ⟨model.singleton x, model.singleton y,
    fun same => different (model.singleton_injective same), ?_⟩
  intro u
  constructor
  · intro member
    obtain ⟨z, hz, single⟩ := (model.singletons_spec a u).mp member
    rcases (pair z).mp hz with same | same
    · exact .inl (model.pair_unique (same ▸ single) (model.singleton_spec x))
    · exact .inr (model.pair_unique (same ▸ single) (model.singleton_spec y))
  · rintro (rfl | rfl)
    · exact (model.singletons_spec a _).mpr ⟨x, (pair x).mpr (.inl rfl), model.singleton_spec x⟩
    · exact (model.singletons_spec a _).mpr ⟨y, (pair y).mpr (.inr rfl), model.singleton_spec y⟩

theorem atLeastThree_powerset {a : V} (h : AtLeastTwo E a) : AtLeastThree E (model.powerset a) := by
  obtain ⟨x, y, hx, hy, different⟩ := h
  have emptyMember : E model.empty (model.powerset a) :=
    (model.powerset_spec a _).mpr ⟨model.empty_set, fun z hz => (model.empty_spec z hz).elim⟩
  have singletonMember (z : V) (hz : E z a) : E (model.singleton z) (model.powerset a) := by
    apply (model.powerset_spec a _).mpr
    refine ⟨model.singleton_set z, ?_⟩
    intro w hw
    exact ((model.mem_singleton w z).mp hw).symm ▸ hz
  have nonempty (z : V) : model.empty ≠ model.singleton z := by
    intro same
    have hz := (model.mem_singleton z z).mpr rfl
    rw [← same] at hz
    exact model.empty_spec z hz
  exact ⟨model.empty, model.singleton x, model.singleton y, emptyMember,
    singletonMember x hx, singletonMember y hy, nonempty x, nonempty y,
    fun same => different (model.singleton_injective same)⟩

theorem two_injects_atLeastTwo {a b : V} (source : Two E a) (target : AtLeastTwo E b) :
    Injects E a b := model.homogeneousGraphs.two_injects_atLeastTwo source target

theorem powerset_not_injects_two {a b : V} (source : AtLeastTwo E a) (target : Two E b) :
    ¬Injects E (model.powerset a) b :=
  fun injection => target.not_atLeastThree ((model.atLeastThree_powerset source).mono injection)

end SetModel
end OpenTuring.Theory.NFU
