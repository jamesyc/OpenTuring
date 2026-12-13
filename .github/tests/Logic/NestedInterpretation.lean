module
import OpenTuring.FirstOrder.DirectTranslation.Composition

open FFL FFL.FirstOrder OpenTuring.FirstOrder

example {Host Intermediate Guest : Language} [Host.Eq] [Intermediate.Eq] [Guest.Eq]
    {T : Theory Host} {U : Theory Intermediate} [𝗘𝗤 Host ⪯ T] [𝗘𝗤 Intermediate ⪯ U]
    (outer : DirectTranslation T Intermediate) (inner : DirectTranslation U Guest)
    (axioms : ∀ p ∈ U, T ⊢ outer.translate p)
    {M : Type} [Nonempty M] [Tarski.Structure Host M] [Tarski.Structure.Eq Host M]
    [M↓[Host] ⊧* T] (sentence : Sentence Guest) :
    letI := outer.models_intermediate axioms (M := M)
    M↓[Host] ⊧ outer.composeSentence inner sentence ↔
      (inner.Model (outer.Model M))↓[Guest] ⊧ sentence := by
  let := outer.models_intermediate axioms (M := M)
  exact outer.models_composeSentence inner sentence

example {Host Guest : Language} [Host.Eq] [Guest.Eq] {T U : Theory Host}
    [𝗘𝗤 Host ⪯ U] (templates : DirectTemplates Host Guest)
    (h : templates.WellDefinedIn T) (weaker : T ⪯ U) :
    (DirectTranslation.ofWellDefined templates (h.mono weaker)).toTemplates = templates := rfl

example {Host Intermediate Guest : Language} [Host.Eq] [Intermediate.Eq] [Guest.Eq]
    {T : Theory Host} {U : Theory Intermediate} [𝗘𝗤 Host ⪯ T] [𝗘𝗤 Intermediate ⪯ U]
    (outer : DirectTranslation T Intermediate) (inner : DirectTranslation U Guest)
    (axioms : ∀ p ∈ U, T ⊢ outer.translate p)
    {M : Type} [Nonempty M] [Tarski.Structure Host M] [Tarski.Structure.Eq Host M]
    [M↓[Host] ⊧* T] (sentence : Sentence Guest) :
    letI := outer.models_intermediate axioms (M := M)
    M↓[Host] ⊧ (outer.comp inner axioms).translate sentence ↔
      (inner.Model (outer.Model M))↓[Guest] ⊧ sentence := by
  let := outer.models_intermediate axioms (M := M)
  exact (outer.comp_translate_iff inner axioms sentence).trans (outer.models_composeSentence inner sentence)
