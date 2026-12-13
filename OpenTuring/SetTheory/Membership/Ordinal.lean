module
public import OpenTuring.SetTheory.Membership.Context

/-! Ordinality and its inheritance laws for an arbitrary membership relation. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership
variable {V : Type u} {E : V → V → Prop}

/-- Use model-internal wellordering before establishing Foundation.
The transitivity requirements agree with the usual ordinal definition
once Foundation is available. -/
structure Ordinal (E : V → V → Prop) (a : V) : Prop where
  transitive : Transitive E a
  members_transitive : ∀ x, E x a → Transitive E x
  ordered : WellOrderOn E E a

theorem Ordinal.of_mem {a b : V} (h : Ordinal E a) (hb : E b a) : Ordinal E b where
  transitive := h.members_transitive b hb
  members_transitive x hx := h.members_transitive x (h.transitive b hb x hx)
  ordered := WellOrderOn.restrict h.ordered (h.transitive b hb)

theorem Ordinal.not_mem_self {a : V} (h : Ordinal E a) : ¬E a a :=
  fun ha => h.ordered.irrefl a ha ha

theorem Ordinal.exists_least {a b : V} (h : Ordinal E a) (hb : Subset E b a)
    (nonempty : NonemptySet E b) : ∃ x, Least E E b x :=
  h.ordered.least b hb nonempty

theorem Ordinal.hasMinima {height : V} (ord : Ordinal E height) :
    HasMinima E height := by
  intro bad sub nonempty
  obtain ⟨i, hi, least⟩ := ord.ordered.least bad sub nonempty
  refine ⟨i, hi, fun j hji hj => ?_⟩
  rcases least j hj with rfl | hij
  · exact ord.ordered.irrefl i (sub i hi) hji
  · exact WellOrderOn.asymm ord.ordered (sub i hi) (sub j hj) hij hji

end OpenTuring.SetTheory.Membership
