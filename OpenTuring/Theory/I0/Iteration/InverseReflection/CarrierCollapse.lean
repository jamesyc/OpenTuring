module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Descent

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Collapse
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (x y : V) => x ∈ y)

/-- If the intersection of a witness hull with the large carrier is
precisely the inverse map's range, Mostowski collapse recovers the
actual smaller carrier and all of its points. -/
theorem collapse_inverse_carrier {A C H T g J : V} (small : IsTransitive A) (large : IsTransitive C)
    (collapse : MostowskiCollapse H E T g) (old : C ∈ H) (fn : J ∈ C ^ A)
    (carrier : H ∩ C = range J)
    (reflects : ∀ a ∈ A, ∀ b ∈ A, a ∈ b ↔ value J a ∈ value J b) :
    value g C = A ∧ ∀ a ∈ A, value g (value J a) = a := by
  let F (a : V) := value g (value J a)
  have inHull {a : V} (ha : a ∈ A) : value J a ∈ H :=
    (mem_inter_iff.mp (carrier.symm ▸ mem_range_of_kpair_mem (function_value_entry fn ha))).1
  have atF {a : V} (ha : a ∈ A) : (⟨value J a,F a⟩ₖ : V) ∈ g := function_value_entry collapse.function (inHull ha)
  have valueIn {a : V} (ha : a ∈ A) := (mem_of_mem_functions collapse.function (atF ha)).2
  let bad := sep A (fun a => F a ≠ a) (by unfold F; definability)
  have members {a : V} : a ∈ bad ↔ a ∈ A ∧ F a ≠ a := mem_sep_iff
  have recovers (a : V) (ha : a ∈ A) : F a = a := by
    by_contra mismatch
    let _ : IsNonempty bad := ⟨a,members.mpr ⟨ha,mismatch⟩⟩
    obtain ⟨b,hb,minimum⟩ := SetTheory.foundation bad
    obtain ⟨belongs,wrong⟩ := members.mp hb
    have prior {z : V} (zb : z ∈ b) : F z = z := by
      by_contra ne
      exact minimum z (members.mpr ⟨small.transitive b belongs z zb,ne⟩) zb
    apply wrong
    apply mem_ext_iff.mpr
    intro z
    constructor
    · intro zF
      have zT := collapse.transitive.transitive _ (valueIn belongs) _ zF
      obtain ⟨p,atP⟩ := mem_range_iff.mp (collapse.onto.symm ▸ zT)
      have pH := (mem_of_mem_functions collapse.function atP).1
      have edge := (collapse.reflects p (value J b) z (F b) atP (atF belongs)).2.mpr zF
      have pC := large.transitive _ (mem_of_mem_functions fn (function_value_entry fn belongs)).2 _ edge
      obtain ⟨x,e⟩ := mem_range_iff.mp (carrier ▸ (show p ∈ H ∩ C from mem_inter_iff.mpr ⟨pH,pC⟩))
      have hx := (mem_of_mem_functions fn e).1
      letI := IsFunction.of_mem fn
      have eq := value_of_entry e
      have xb := (reflects x hx b belongs).mpr (eq.symm ▸ edge)
      letI := IsFunction.of_mem collapse.function
      have same : F x = z := IsFunction.unique (atF hx) (eq.symm ▸ atP)
      exact (same.symm.trans (prior xb)).symm ▸ xb
    · intro zb
      have za := small.transitive b belongs z zb
      have edge := (reflects z za b belongs).mp zb
      exact prior zb ▸ (collapse.reflects _ _ _ _ (atF za) (atF belongs)).2.mp edge
  refine ⟨mem_ext_iff.mpr (fun z => ?_),recovers⟩
  have atC := function_value_entry collapse.function old
  constructor
  · intro hit
    have zT := collapse.transitive.transitive _ (mem_of_mem_functions collapse.function atC).2 _ hit
    obtain ⟨p,atP⟩ := mem_range_iff.mp (collapse.onto.symm ▸ zT)
    have pH := (mem_of_mem_functions collapse.function atP).1
    have pC := (collapse.reflects p C z (value g C) atP atC).2.mpr hit
    obtain ⟨x,e⟩ := mem_range_iff.mp (carrier ▸ (show p ∈ H ∩ C from mem_inter_iff.mpr ⟨pH,pC⟩))
    have hx := (mem_of_mem_functions fn e).1
    letI := IsFunction.of_mem fn
    letI := IsFunction.of_mem collapse.function
    have same : F x = z := IsFunction.unique (atF hx) ((value_of_entry e).symm ▸ atP)
    exact (same.symm.trans (recovers _ hx)).symm ▸ hx
  · intro hz
    have zC := (mem_of_mem_functions fn (function_value_entry fn hz)).2
    exact recovers z hz ▸ (collapse.reflects _ C _ _ (atF hz) atC).2.mp zC

end OpenTuring.Theory.I0.Iteration.InverseReflection
