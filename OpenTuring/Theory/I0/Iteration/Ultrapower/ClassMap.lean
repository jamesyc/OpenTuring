module
public import OpenTuring.Theory.I0.Iteration.Witness
public import OpenTuring.SetTheory.Classes.RelativeConstructibleReflection

public section


open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory

open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local irreducible] MapAt

noncomputable def Witness.classMap {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (x : ConstructiblePoint X) : ConstructiblePoint X :=
  let image := (w.class_image x.property).exists
  ⟨Classical.choose image, (Classical.choose_spec image).1⟩

theorem Witness.classMap_at {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (x : ConstructiblePoint X) : MapAt X U x.val (w.classMap x).val :=
  (Classical.choose_spec (w.class_image x.property).exists).2

end OpenTuring.Theory.I0.Iteration
