module
public import OpenTuring.Theory.NF.FinitePresentation.Completeness
public import OpenTuring.Theory.NF.Completeness
public import OpenTuring.Logic.Membership.Foundation.Scoped
public import Foundation.FirstOrder.LK.Eq

/-! The finite NF presentation in the ordinary Foundation membership language.
Five explicitly listed logical equality sentences accompany the sixteen
translated membership sentences. All models and proofs use the existing LK
backend. Cantorian sets are an optional extension in a separate file. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership.Foundation

def equalitySentences : List SetTheorySentence :=
  [Theory.Eq.refl ℒₛₑₜ,Theory.Eq.symm ℒₛₑₜ,Theory.Eq.trans ℒₛₑₜ,
    Theory.Eq.relExt Language.Set.Rel.eq,Theory.Eq.relExt Language.Set.Rel.mem]

theorem mem_equalitySentences {p : SetTheorySentence} :
    p ∈ equalitySentences ↔ p ∈ 𝗘𝗤 ℒₛₑₜ := by
  constructor
  · intro h
    simp only [equalitySentences,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact .symm
    · exact .trans
    · exact .relExt _
    · exact .relExt _
  · intro h
    cases h with
    | refl => simp [equalitySentences]
    | symm => simp [equalitySentences]
    | trans => simp [equalitySentences]
    | funcExt f => exact nomatch f
    | relExt r => cases r <;> simp [equalitySentences]

def sourceSentences : List SetTheorySentence :=
  axioms.attach.map (fun p => toFoundation ⟨p.val,FinitePresentation.closed p.property⟩)

theorem mem_sourceSentences {p : SetTheorySentence} : p ∈ sourceSentences ↔
    ∃ q : OpenTuring.Logic.Membership.Formula, ∃ member : Axiom q,
      p = toFoundation ⟨q,FinitePresentation.closed member⟩ := by
  simp only [sourceSentences,List.mem_map]
  constructor
  · rintro ⟨⟨q,hq⟩,_,rfl⟩
    exact ⟨q,hq,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q,hq⟩,List.mem_attach _ _,rfl⟩

def sentences : List SetTheorySentence := equalitySentences ++ sourceSentences

def theory : SetTheory := {p | p ∈ sentences}

theorem mem_theory {p : SetTheorySentence} : p ∈ theory ↔ p ∈ 𝗘𝗤 ℒₛₑₜ ∨
    ∃ q : OpenTuring.Logic.Membership.Formula, ∃ member : Axiom q,
      p = toFoundation ⟨q,FinitePresentation.closed member⟩ := by
  simp only [theory,Set.mem_ofPred_eq,sentences,List.mem_append,
    mem_equalitySentences,mem_sourceSentences]

instance : 𝗘𝗤 ℒₛₑₜ ⪯ theory :=
  Entailment.WeakerThan.ofSubset (fun _ h => mem_theory.mpr (.inl h))

theorem axiom_mem {q : OpenTuring.Logic.Membership.Formula} (member : Axiom q) :
    toFoundation ⟨q,FinitePresentation.closed member⟩ ∈ theory :=
  mem_theory.mpr (.inr ⟨q,member,rfl⟩)

theorem sentences_length : sentences.length = 21 := by
  simp only [sentences,List.length_append,equalitySentences,List.length_cons,List.length_nil,
    sourceSentences,List.length_map,List.length_attach,length_axioms]

variable {V : Type u} [SetStructure V] [Nonempty V]

theorem models_theory_iff : V↓[ℒₛₑₜ] ⊧* theory ↔ NF.SetModel (fun x y : V => x ∈ y) := by
  constructor
  · intro valid
    apply FinitePresentation.setModel (inferInstance : Nonempty V)
    intro p hp env
    exact (toFoundation_models ⟨p,FinitePresentation.closed hp⟩ env).mp
      (valid.models _ (axiom_mem hp))
  · intro model
    refine ⟨?_⟩
    intro p hp
    rcases mem_theory.mp hp with logical | ⟨q,member,rfl⟩
    · exact (inferInstance : V↓[ℒₛₑₜ] ⊧* 𝗘𝗤 ℒₛₑₜ).models _ logical
    · exact (toFoundation_models ⟨q,FinitePresentation.closed member⟩
        (fun _ => Classical.choice ‹Nonempty V›)).mpr
        (valid_of_nf model q member _)

theorem complete (p : SetTheorySentence)
    (valid : ∀ (V : Type) [SetStructure V] [Nonempty V],
      NF.SetModel (fun x y : V => x ∈ y) → V↓[ℒₛₑₜ] ⊧ p) : theory ⊢ p := by
  apply SetTheory.complete
  intro V _ _ hV
  exact valid V (models_theory_iff.mp hV)

/-- External transfer preserves the translated sentence literally. -/
theorem of_nf (p : OpenTuring.Logic.Membership.Sentence) (proof : NF.Provable p.formula) :
    theory ⊢ toFoundation p := by
  apply complete
  intro V _ _ model
  exact (toFoundation_models p (fun _ => Classical.choice ‹Nonempty V›)).mpr
    (OpenTuring.Logic.Membership.Theory.provable_valid _ model.assignmentValid proof _)

theorem to_nf (p : OpenTuring.Logic.Membership.Sentence) (proof : theory ⊢ toFoundation p) :
    NF.Provable p.formula := by
  apply NF.complete p.bound
  intro V E model env
  let : SetStructure V := ⟨fun y x => E x y⟩
  let : Nonempty V := model.nonempty
  exact (toFoundation_models p env).mp (models_of_provable
    (models_theory_iff.mpr model) proof)

theorem derives_iff (p : OpenTuring.Logic.Membership.Sentence) :
    theory ⊢ toFoundation p ↔ NF.Provable p.formula := ⟨to_nf p,of_nf p⟩

theorem consistent_iff : Entailment.Consistent theory ↔ NF.Consistent := by
  rw [Entailment.consistent_iff_unprovable_bot]
  exact not_congr (derives_iff ⟨.bot,trivial⟩)

end OpenTuring.Theory.NF.FinitePresentation.Foundation
