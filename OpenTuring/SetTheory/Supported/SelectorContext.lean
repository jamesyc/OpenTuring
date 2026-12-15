module
public import OpenTuring.SetTheory.Graphs.FunctionGraphValues
public import OpenTuring.SetTheory.Omega.NaturalBounds

/-! A represented context for local binary selectors. The neighborhood is
an arbitrary graph, and each fixed natural slot can be read uniformly. No
particular displacement table or operation vocabulary is built into it. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.SelectorContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def pack (neighborhood first second : V) : V := ⟨neighborhood,⟨first,second⟩ₖ⟩ₖ
noncomputable def neighborhood (context : V) : V := kpair.π₁ context
noncomputable def first (context : V) : V := kpair.π₁ (kpair.π₂ context)
noncomputable def second (context : V) : V := kpair.π₂ (kpair.π₂ context)
noncomputable def level (slot : Nat) (context : V) : V := value (neighborhood context) (slot : V)
noncomputable def levels {height : Nat} (slots : Fin height → Nat) (context : V) : Fin height → V :=
  fun i => level (slots i) context

theorem pack_defined : ℒₛₑₜ-function₃[V] (pack : V → V → V → V) := by unfold pack; definability
theorem neighborhood_defined : ℒₛₑₜ-function₁[V] (neighborhood : V → V) := by unfold neighborhood; definability
theorem first_defined : ℒₛₑₜ-function₁[V] (first : V → V) := by unfold first; definability
theorem second_defined : ℒₛₑₜ-function₁[V] (second : V → V) := by unfold second; definability
theorem level_defined (slot : Nat) : ℒₛₑₜ-function₁[V] (level (V := V) slot) := by unfold level neighborhood; definability

@[simp] theorem neighborhood_pack (graph left right : V) : neighborhood (pack graph left right) = graph := by
  simp only [neighborhood,pack,kpair.π₁_kpair]
@[simp] theorem first_pack (graph left right : V) : first (pack graph left right) = left := by
  simp only [first,pack,kpair.π₁_kpair,kpair.π₂_kpair]
@[simp] theorem second_pack (graph left right : V) : second (pack graph left right) = right := by
  simp only [second,pack,kpair.π₂_kpair]
@[simp] theorem level_pack (slot : Nat) (graph left right : V) :
    level slot (pack graph left right) = value graph (slot : V) := by
  simp only [level,neighborhood_pack]

end OpenTuring.SetTheory.Supported.SelectorContext
