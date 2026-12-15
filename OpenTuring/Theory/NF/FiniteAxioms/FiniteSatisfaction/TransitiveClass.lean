module
public import OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.EndEmbedding
public import OpenTuring.SetTheory.Classes.TransitiveClassGraphs

/-! The actual truth-set witness constructed in a transitive ZF class
satisfies the same bounded finite checker in the ambient ZF universe. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem satisfied_transitiveClass_iff (truth cutoff : Subtype P) :
    Satisfied truth cutoff ↔ Satisfied truth.val cutoff.val :=
  satisfied_endEmbedding_iff TransitiveClass.inclusion truth cutoff

theorem satDef_transitiveClass_iff (truth cutoff : Subtype P) :
    satDef.Evalb ![truth,cutoff] ↔ satDef.Evalb ![truth.val,cutoff.val] :=
  satDef_endEmbedding_iff TransitiveClass.inclusion truth cutoff

end OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction
