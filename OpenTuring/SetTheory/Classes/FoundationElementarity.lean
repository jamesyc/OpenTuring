module
public import OpenTuring.SetTheory.Coding.FoundationFormulaEncoding

/-! An internally elementary graph preserves ordinary first-order formulas. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

structure ReadsTuple (graph args images : V) : Prop where
  sequence : Seq images
  length : lh images = lh args
  each : ∀ i ∈ lh args, ⟨znth args i, znth images i⟩ₖ ∈ graph

theorem readsTuple_defines :
    Defined (fun v : Fin 3 → V => ReadsTuple (v 0) (v 1) (v 2)) readsTupleDef :=
  .mk fun v => by
    simp [readsTupleDef, seq.defined.iff, lh.defined.iff, znth.defined.iff, at_defines.iff]
    exact ⟨fun ⟨valid, length, reads⟩ => ⟨valid, length.symm, reads⟩,
      fun h => ⟨h.sequence, h.length.symm, h.each⟩⟩

def PreservesSatisfaction (source target graph : V) : Prop :=
  ∀ word, IsFormulaWord word → ∀ i ∈ lh word,
    ∀ args, Tuple source args (nodeArity word i) → ∀ images, ReadsTuple graph args images →
      (Satisfies source word i args ↔ Satisfies target word i images)

theorem preservesSatisfaction_defines :
    Defined (fun v : Fin 3 → V => PreservesSatisfaction (v 0) (v 1) (v 2)) preservesSatisfactionDef :=
  .mk fun v => by
    simp [preservesSatisfactionDef, PreservesSatisfaction, formulaWord_defines.iff,
      lh.defined.iff, arity_defines.iff, tuple_defines.iff, readsTuple_defines.iff, satisfies_defines.iff]

theorem PreservesSatisfaction.eval_iff {d e g : V} (preserves : PreservesSatisfaction d e g)
    {n : Nat} (p : SetTheorySemisentence n) (args : Fin n → StagePoint d) (images : Fin n → StagePoint e)
    (entries : ∀ i, ⟨(args i).val, (images i).val⟩ₖ ∈ g) :
    p.Evalb args ↔ p.Evalb images := by
  have empty : IsFormulaWord (∅ : V) := by simp [IsFormulaWord]
  obtain ⟨word, i, encoded⟩ := encode_foundation_formula p ∅ empty
  obtain ⟨tuple, input⟩ := matching_arguments_exist args
  obtain ⟨out, image⟩ := matching_arguments_exist images
  have reads : ReadsTuple g tuple out := by
    refine ⟨image.tuple.1, image.tuple.2.1.trans input.tuple.2.1.symm, ?_⟩
    intro j inside
    obtain ⟨slot, rfl⟩ := mem_ofNat_iff.mp (input.tuple.2.1 ▸ inside)
    have first : znth tuple (slot.val : V) = (args slot.rev).val := by
      simpa only [Fin.rev_rev] using input.reads slot.rev
    have last : znth out (slot.val : V) = (images slot.rev).val := by
      simpa only [Fin.rev_rev] using image.reads slot.rev
    rw [first, last]
    exact entries slot.rev
  have law := preserves word encoded.formed i encoded.indexMem tuple
    (encoded.arity.symm ▸ input.tuple) out reads
  exact (encoded.evaluates input).symm.trans (law.trans (encoded.evaluates image))

end OpenTuring.SetTheory.Classes
