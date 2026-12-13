module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Backward
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Prescriptions

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem inverse_agrees_at_cut {S D W J maps c n : V} (sys : CarrierSystem S maps) (sub : D ⊆ S)
    (fn : J ∈ W ^ D) (reads : ∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue S maps x y)
    (hn : n ∈ (ω : V)) (subsetClosed : ∀ a ⊆ c, a ∈ D)
    (fixed : ∀ m ∈ (ω : V), n ⊆ m → ∀ a ⊆ c, value (znth maps m) a = a) {x : V} (xc : x ⊆ c) :
    value J x = value (inversePrefix S maps n) x := by
  have hx := subsetClosed x xc
  exact inverseValue_unique ((reads x hx _).mp (function_value_entry fn hx))
    (inverseValue_at sys hn (sub x hx) (fun m hm nm => fixed m hm nm x xc))

/-- The prescribed old slice arguments keep each chosen source subset
fixed under the change from the old inverse limit to its root. -/
theorem limit_root_agreement {S D W J K old new A cuts tests : V}
    (sub : D ⊆ W) (large : W ⊆ S)
    (base : CarrierSystem S old) (refined : CarrierSystem S new)
    (oldSub : ∀ n ∈ (ω : V), ∀ a ∈ S, ∀ b ∈ S, a ⊆ b ↔ value (znth old n) a ⊆ value (znth old n) b)
    (newSub : ∀ n ∈ (ω : V), ∀ a ∈ S, ∀ b ∈ S, a ⊆ b ↔ value (znth new n) a ⊆ value (znth new n) b)
    (oldFn : J ∈ W ^ D) (newFn : K ∈ W ^ D)
    (oldRead : ∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue S old x y)
    (newRead : ∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ K ↔ InverseValue S new x y)
    (inside : ∀ n ∈ (ω : V), znth cuts n ∈ D) (cover : ∀ x ∈ D, ∃ n ∈ (ω : V), x ⊆ znth cuts n)
    (subsets : ∀ n ∈ (ω : V), ∀ x ⊆ znth cuts n, x ∈ D)
    (fixOld : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ⊆ m → ∀ x ⊆ znth cuts n, value (znth old m) x = x)
    (fixNew : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ⊆ m → ∀ x ⊆ znth cuts n, value (znth new m) x = x)
    (slices : ∀ n ∈ (ω : V), znth tests n = A ∩ znth cuts n)
    (agree : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V),
      value (znth new n) (prescribedArgument S old tests n m) = value (znth old n) (prescribedArgument S old tests n m))
    : carrierLift W K A = carrierLift W J A := by
  have DS := subset_trans sub large
  have cmp {J maps : V} (fn : J ∈ W ^ D) (sys : CarrierSystem S maps)
      (reads : ∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue S maps x y)
      (step : ∀ n ∈ (ω : V), ∀ a ∈ S, ∀ b ∈ S, a ⊆ b ↔ value (znth maps n) a ⊆ value (znth maps n) b) :
      ∀ x ∈ D, ∀ y ∈ D, x ⊆ y → value J x ⊆ value J y := fun _ hx _ hy =>
    (inverse_test DS sys (mem_function_of_mem_function_of_subset fn large) reads
      (Subset.defined_isSubsetOf (V := V)).to_definable step hx hy).mp
  have clip (n : V) : A ∩ znth cuts n ⊆ znth cuts n := fun x hx => (mem_inter_iff.mp hx).2
  have agreeAt (n : V) (hn : n ∈ (ω : V)) :
      value K (A ∩ znth cuts n) = value J (A ∩ znth cuts n) := by
    have lower (i : V) (hi : i ∈ (ω : V)) := DS _ ((slices i hi).symm ▸ subsets i hi _ (clip i))
    have prefixEq := replacement_prefix_agreement base refined lower agree n hn 0 zero_mem_ω
    rw [OpenTuring.OmegaInterpretation.zero_add n hn,slices n hn,prefix_from_zero hn,prefix_from_zero hn] at prefixEq
    exact (inverse_agrees_at_cut refined DS newFn newRead hn (subsets n hn) (fixNew n hn) (clip n)).trans
      (prefixEq.trans (inverse_agrees_at_cut base DS oldFn oldRead hn (subsets n hn) (fixOld n hn) (clip n)).symm)
  exact lift_eq_of_cut_agreement sub newFn oldFn (cmp newFn refined newRead newSub) (cmp oldFn base oldRead oldSub)
    inside (fun n hn => subsets n hn _ (clip n)) cover agreeAt

end OpenTuring.Theory.I0.Iteration.InverseReflection
