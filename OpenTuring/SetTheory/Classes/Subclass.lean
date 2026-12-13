module
public import OpenTuring.SetTheory.Classes.TransitiveClassRanks
public import OpenTuring.SetTheory.Graphs.EndEmbeddingSubsets

/-! Membership and subset preservation for nested transitive classes. -/
@[expose] public section
namespace OpenTuring.SetTheory.Classes.TransitiveClass
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] {P Q : V → Prop} [TransitiveClass P] [TransitiveClass Q]

/-- Inclusion of one transitive class in another adds no members to an old set. -/
def subclassEmbedding (included : ∀ ⦃x⦄, P x → Q x) : MembershipEndEmbedding (Subtype P) (Subtype Q) where
  toFun x := ⟨x.val, included x.property⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun y : Subtype Q => y.val) h)
  mem_image y x := ⟨fun h => ⟨⟨y.val, TransitiveClass.mem x.property h⟩, h, Subtype.ext rfl⟩,
    fun ⟨_, h, eq⟩ => eq.symm ▸ h⟩

/-- Subset preservation at a carrier asks exactly that each subset in the
larger class already belongs to the smaller one. -/
theorem subclass_preservesSubsets_iff (included : ∀ ⦃x⦄, P x → Q x) (c : Subtype P) :
    (subclassEmbedding included).PreservesSubsets c ↔ ∀ a ⊆ c.val, Q a → P a := by
  constructor
  · intro preserved a sub inside
    let A : Subtype Q := ⟨a, inside⟩
    obtain ⟨b, _, eq⟩ := preserved A ((subset_iff A _).mpr sub)
    have values : a = b.val := congrArg (fun y : Subtype Q => y.val) eq
    exact values.symm ▸ b.property
  · intro old a sub
    have below := (subset_iff a _).mp sub
    let b : Subtype P := ⟨a.val, old a.val below a.property⟩
    exact ⟨b, (subset_iff b c).mpr below, Subtype.ext rfl⟩

end OpenTuring.SetTheory.Classes.TransitiveClass
