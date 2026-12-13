module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleFormulas
public import OpenTuring.SetTheory.Classes.TransitiveClassGraphs
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel

/-! Graph and ordered-pair absoluteness for the relative constructible class. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "W" => ConstructiblePoint X

theorem class_pair_val (a b : W) : ({a,b} : W).val = ({a.val,b.val} : V) :=
  TransitiveClass.inclusion.map_pair a b

theorem class_kpair_val (a b : W) : (⟨a,b⟩ₖ : W).val = (⟨a.val,b.val⟩ₖ : V) :=
  TransitiveClass.inclusion.map_kpair a b

theorem class_entry_iff (f a b : W) : (⟨a,b⟩ₖ : W) ∈ f ↔ (⟨a.val,b.val⟩ₖ : V) ∈ f.val :=
  TransitiveClass.entry_iff f a b

omit [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem class_pair_components (f : W) {a b : V} (edge : (⟨a,b⟩ₖ : V) ∈ f.val) :
    RelativeConstructible X a ∧ RelativeConstructible X b :=
  TransitiveClass.pair_components f edge

theorem class_range_val (f : W) : (range f).val = range f.val := TransitiveClass.range_val f

theorem class_function_iff (f A B : W) : f ∈ B ^ A ↔ f.val ∈ B.val ^ A.val :=
  TransitiveClass.function_iff f A B

theorem class_sUnion_val (a : W) : (⋃ˢ a).val = ⋃ˢ a.val := TransitiveClass.sUnion_val a

end OpenTuring.SetTheory.Classes
