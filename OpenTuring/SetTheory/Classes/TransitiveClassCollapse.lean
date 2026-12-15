module
public import OpenTuring.SetTheory.Classes.TransitiveClassGraphs
public import OpenTuring.SetTheory.Collapse.Mostowski

/-! A represented Mostowski collapse in a transitive inner class remains an
actual collapse of the same graph in the ambient model. This transfers the
ranking graph, rather than an assertion of well-foundedness, so new ambient
subsets of the source domain cause no loss of the minimum property. -/
@[expose] public section
namespace OpenTuring.SetTheory.Classes.TransitiveClass
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Collapse
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem collapse_val {r : Subtype P → Subtype P → Prop} {ambient : V → V → Prop}
    (reading : ∀x y : Subtype P, ambient x.val y.val ↔ r x y)
    {domain values graph : Subtype P} (collapse : MostowskiCollapse domain r values graph) :
    MostowskiCollapse domain.val ambient values.val graph.val := by
  refine ⟨(transitive_iff values).mp collapse.transitive,
    (function_iff graph domain values).mp collapse.function,?_,?_⟩
  · exact (range_val graph).symm.trans (congrArg Subtype.val collapse.onto)
  · intro a b x y first second
    obtain ⟨aIn,xIn⟩ := pair_components graph first
    obtain ⟨bIn,yIn⟩ := pair_components graph second
    let a' : Subtype P := ⟨a,aIn⟩
    let b' : Subtype P := ⟨b,bIn⟩
    let x' : Subtype P := ⟨x,xIn⟩
    let y' : Subtype P := ⟨y,yIn⟩
    have reflects := collapse.reflects a' b' x' y'
      ((entry_iff graph a' x').mpr first) ((entry_iff graph b' y').mpr second)
    exact ⟨Subtype.ext_iff.symm.trans (reflects.1.trans Subtype.ext_iff),
      (reading a' b').trans reflects.2⟩

end OpenTuring.SetTheory.Classes.TransitiveClass
