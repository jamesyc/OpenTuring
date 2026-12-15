module
public import OpenTuring.Theory.NF.FinitePresentation.Foundation.Theory
public import OpenTuring.Theory.NF.FinitePresentation.Cantorian

/-! The separately adjoined CS sentence in the finite Foundation backend. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership.Foundation
open OpenTuring.SetTheory

def csSentence : SetTheorySentence := toFoundation Cantorian.axiomSentence

def sentencesWithCS : List SetTheorySentence := sentences ++ [csSentence]

def withCStheory : SetTheory := {p | p ∈ sentencesWithCS}

theorem mem_withCStheory {p : SetTheorySentence} : p ∈ withCStheory ↔ p ∈ theory ∨ p = csSentence := by
  simp [withCStheory,sentencesWithCS,theory]

theorem theory_subset : theory ⊆ withCStheory := fun _ h => mem_withCStheory.mpr (.inl h)

instance : theory ⪯ withCStheory := Entailment.WeakerThan.ofSubset theory_subset

instance : 𝗘𝗤 ℒₛₑₜ ⪯ withCStheory :=
  Entailment.WeakerThan.ofSubset fun _ h => theory_subset (mem_theory.mpr (.inl h))

theorem csSentence_mem : csSentence ∈ withCStheory := mem_withCStheory.mpr (.inr rfl)

theorem sentencesWithCS_length : sentencesWithCS.length = 22 := by
  simp [sentencesWithCS,sentences_length]

variable {V : Type u} [SetStructure V] [Nonempty V]

theorem models_withCStheory_iff :
    V↓[ℒₛₑₜ] ⊧* withCStheory ↔ NF.CSModel (fun x y : V => x ∈ y) := by
  constructor
  · intro valid
    have ordinary := models_theory_iff.mp (models_of_subtheory valid)
    have cs := valid.models _ csSentence_mem
    have source := (toFoundation_models Cantorian.axiomSentence
      (fun _ => Classical.choice ‹Nonempty V›)).mp cs
    exact ⟨ordinary,(Cantorian.eval_axiomSentence _).mp source⟩
  · intro model
    refine ⟨?_⟩
    intro p hp
    rcases mem_withCStheory.mp hp with ordinary | rfl
    · exact (models_theory_iff.mpr model.toSetModel).models _ ordinary
    · exact (toFoundation_models Cantorian.axiomSentence
        (fun _ => Classical.choice ‹Nonempty V›)).mpr
        ((Cantorian.eval_axiomSentence _).mpr model.cantorianSets)

theorem withCS_complete (p : SetTheorySentence)
    (valid : ∀ (V : Type) [SetStructure V] [Nonempty V],
      NF.CSModel (fun x y : V => x ∈ y) → V↓[ℒₛₑₜ] ⊧ p) : withCStheory ⊢ p := by
  apply SetTheory.complete
  intro V _ _ hV
  exact valid V (models_withCStheory_iff.mp hV)

theorem withCS_of_nf (p : OpenTuring.Logic.Membership.Sentence)
    (proof : OpenTuring.Logic.Membership.Theory.Derives NF.withCS p.formula) :
    withCStheory ⊢ toFoundation p := by
  apply withCS_complete
  intro V _ _ model
  exact (toFoundation_models p (fun _ => Classical.choice ‹Nonempty V›)).mpr
    (OpenTuring.Logic.Membership.Theory.provable_valid _
      (NF.csModel_iff_assignmentValid.mp model).2 proof _)

theorem withCS_to_nf (p : OpenTuring.Logic.Membership.Sentence)
    (proof : withCStheory ⊢ toFoundation p) :
    OpenTuring.Logic.Membership.Theory.Derives NF.withCS p.formula := by
  apply FinitePresentation.withCS_to_nf
  apply FinitePresentation.withCS_complete p.bound
  intro V E model env
  let : SetStructure V := ⟨fun y x => E x y⟩
  let : Nonempty V := model.nonempty
  exact (toFoundation_models p env).mp (models_of_provable
    (models_withCStheory_iff.mpr model) proof)

theorem withCS_derives_iff (p : OpenTuring.Logic.Membership.Sentence) :
    withCStheory ⊢ toFoundation p ↔ OpenTuring.Logic.Membership.Theory.Derives NF.withCS p.formula :=
  ⟨withCS_to_nf p,withCS_of_nf p⟩

theorem withCS_consistent_iff : Entailment.Consistent withCStheory ↔
    OpenTuring.Logic.Membership.Theory.Consistent NF.withCS := by
  rw [Entailment.consistent_iff_unprovable_bot]
  exact not_congr (withCS_derives_iff ⟨.bot,trivial⟩)

end OpenTuring.Theory.NF.FinitePresentation.Foundation
