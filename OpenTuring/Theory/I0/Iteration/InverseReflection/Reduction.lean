module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Sentence

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.RelativeHierarchy
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The three names in the fixed sentence are the lower rank, its
power-set carrier, and the unchanged length γ. No bad tree is named. -/
@[expose] def StageHasBadRule (W C γ S : V) : Prop :=
  ∃ w c i : Domain (fun x y : V => x ∈ y) S, w.val = W ∧ c.val = C ∧ i.val = γ ∧
    (lower badRuleDef id Empty.elim).eval (domainMem S) ![w,c,i]

theorem stageHasBadRule_iff {W C γ S : V} (tr : IsTransitive S) (hw : W ∈ S) (hc : C ∈ S) (hi : γ ∈ S) :
    StageHasBadRule W C γ S ↔ ∃ r ∈ S, ¬SolvesTable W C γ r := by
  constructor
  · rintro ⟨w,c,i,rfl,rfl,rfl,bad⟩
    exact (bad_rule_in_stage tr w c i).mp bad
  · intro bad
    exact ⟨⟨W,hw⟩,⟨C,hc⟩,⟨γ,hi⟩,rfl,rfl,rfl,(bad_rule_in_stage tr _ _ _).mpr bad⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
