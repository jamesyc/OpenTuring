module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Lift

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.Theory.I0.Iteration
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem prefix_eq_of_agreement (S f g : V) :
    ∀ n ∈ (ω : V), (∀ i ∈ n, znth f i = znth g i) → inversePrefix S f n = inversePrefix S g n := by
  have := inversePrefix_definable S f
  have := inversePrefix_definable S g
  apply naturalNumber_induction (fun n => (∀ i ∈ n, znth f i = znth g i) → inversePrefix S f n = inversePrefix S g n) (by definability)
  · simp only [inversePrefix_zero,implies_true]
  · intro n hn ih before
    rw [inversePrefix_succ S f hn,inversePrefix_succ S g hn,before n (mem_succ_self n),
      ih (fun i hi => before i (mem_succ_iff.mpr (.inr hi)))]

/-- The canonical lift agrees with its old bounded image on every
bounded target cut, even for target points outside the embedding range. -/
theorem lift_inter_cut {D W J A d : V} (fn : J ∈ W ^ D) (sub : D ⊆ W) (transitive : IsTransitive W)
    (subsets : ∀ x ∈ D, ∀ y ⊆ x, y ∈ D) (hd : d ∈ D)
    (mono : ∀ x ∈ D, ∀ y ∈ D, x ⊆ y → value J x ⊆ value J y)
    (inter : ∀ x ∈ D, ∀ y ∈ D, value J (x ∩ y) = value J x ∩ value J y) :
    carrierLift W J A ∩ value J d = value J (A ∩ d) := by
  letI := IsFunction.of_mem fn
  have limited (a b : V) : a ∩ b ⊆ b := fun _ h => (mem_inter_iff.mp h).2
  have inD := subsets d hd _ (limited A d)
  apply mem_ext_iff.mpr
  intro y
  rw [mem_inter_iff,lift_reads]
  constructor
  · rintro ⟨⟨_,b,_,z,entry,hz⟩,yd⟩
    have hb := (mem_of_mem_functions fn entry).1
    have inner := subsets d hd _ (limited (A ∩ b) d)
    have incl : (A ∩ b) ∩ d ⊆ A ∩ d := fun t ht => mem_inter_iff.mpr
      ⟨(mem_inter_iff.mp (mem_inter_iff.mp ht).1).1,(mem_inter_iff.mp ht).2⟩
    apply mono _ inner _ inD incl y
    rw [inter _ hb _ hd]
    exact mem_inter_iff.mpr ⟨(value_of_entry entry).symm ▸ hz,yd⟩
  · intro hy
    have inside := (mem_of_mem_functions fn (function_value_entry fn inD)).2
    exact ⟨⟨transitive.transitive _ inside _ hy,d,sub d hd,_,function_value_entry fn inD,hy⟩,
      mono _ inD d hd (limited A d) y hy⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
