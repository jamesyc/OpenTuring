module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.Theory.I0.Iteration.InverseReflection.LocalRoot

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary at_iff_mem_kpair)
open OpenTuring.SetTheory.Coding.SetElementarity (elementary_preserves_kpair)
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Agreement on one sequence implies agreement on every internally
finite coordinate that it contains. This is the simultaneous prescription
used for bounded arguments in a limit-root refinement. -/
theorem agree_on_sequence {j : V → V} (elem : Elementary (· ∈ ·) j) (nat : ∀ i ∈ (ω : V), j i = i)
    {D k s : V} (transitive : IsTransitive D) (fn : k ∈ D ^ D) (coded : CodedElementary D k)
    (sIn : s ∈ D) (seq : Seq s) (atS : value k s = j s) {i : V} (hi : i ∈ (ω : V)) (slot : i ∈ lh s) :
    value k (znth s i) = j (znth s i) := by
  let E := fun x y : V => x ∈ y
  let z := znth s i
  let p : V := ⟨i,z⟩ₖ
  have entry : p ∈ s := seq.znth slot
  have pairIn := transitive.transitive s sIn p entry
  have ends : ({i,z} : V) ∈ D := transitive.transitive p pairIn _ (by simp [p,kpair])
  have iIn := transitive.transitive _ ends i (by simp)
  have zIn := transitive.transitive _ ends z (by simp)
  obtain ⟨f,graph,elementary⟩ := coded.decoded_elementary
  let fa : Domain E D := ⟨i,iIn⟩
  let fb : Domain E D := ⟨z,zIn⟩
  let pair : Domain E D := ⟨p,pairIn⟩
  let s' : Domain E D := ⟨s,sIn⟩
  have read (x : Domain E D) := (graph.at_iff x _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn x.property))
  have fixed : (f fa).val = i := (graph.at_iff fa i).mp (fixes_natural_ordinals transitive coded i hi iIn)
  have tag := elementary_preserves_kpair transitive elementary (p := pair) (x := fa) (y := fb) rfl
  have m : (f pair).val ∈ (f s').val := (elementary.mem_iff pair s').mp entry
  rw [tag,fixed,read fb,read s',atS] at m
  have mapped := (SetTheoryMap.relation elem (OpenTuring.SetTheory.Coding.SetAssignments.at_defines (V := V)) ![s,i,z]).mp
    ((at_iff_mem_kpair _ _ _).mpr entry)
  change OpenTuring.SetTheory.Coding.AssignmentCode.At E (j s) (j i) (j z) at mapped
  rw [nat i hi] at mapped
  have imageSeq : Seq (j s) := (SetTheoryMap.relation elem SetTheory.seq.defined ![s]).mp seq
  letI := imageSeq.IsFunction
  exact IsFunction.unique m ((at_iff_mem_kpair _ _ _).mp mapped)

end OpenTuring.Theory.I0.Iteration.InverseReflection
