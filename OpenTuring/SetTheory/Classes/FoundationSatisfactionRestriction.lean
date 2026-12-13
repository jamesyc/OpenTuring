module
public import OpenTuring.SetTheory.Classes.FoundationElementarity
public import OpenTuring.SetTheory.Coding.TruthRelativization

/-! Restrict coded elementarity to a transitive set named by the source and target. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ReadsTuple.prepend {g M args images longer longerImages : V}
    (reads : ReadsTuple g args images) (natural : lh args ∈ (ω : V)) (fixed : ⟨M, M⟩ₖ ∈ g)
    (input : Prepends M args longer) (output : Prepends M images longerImages) :
    ReadsTuple g longer longerImages := by
  refine ⟨output.sequence, output.length.trans ((congrArg succ reads.length).trans input.length.symm), ?_⟩
  intro i hi
  rcases (cases_mem_succ_nat natural).2 i (input.length ▸ hi) with first | ⟨j, within, index⟩
  · rw [first, input.head, output.head]
    exact fixed
  · rw [index, input.tail j within, output.tail j (reads.length.symm ▸ within)]
    exact reads.each j within

theorem ReadsTuple.range_subset {M g args images : V} (reads : ReadsTuple g args images)
    (valid : g ∈ M ^ M) : range images ⊆ M := by
  intro y hy
  obtain ⟨i, entry⟩ := mem_range_iff.mp hy
  have inside : i ∈ lh args := reads.length ▸ reads.sequence.lt_lh_of_mem entry
  have yEq : znth images i = y := reads.sequence.znth_eq_of_mem entry
  exact yEq ▸ (mem_of_mem_functions valid (reads.each i inside)).2

/-- A restriction preserving the named domain also preserves all its internally coded formulas. -/
theorem PreservesSatisfaction.restrict {D T M g h : V} (preserves : PreservesSatisfaction D T g)
    (transitive : IsTransitive M) (source : M ∈ D) (target : M ∈ T)
    (insideD : M ⊆ D) (insideT : M ⊆ T) (fixed : ⟨M, M⟩ₖ ∈ g)
    (valid : h ∈ M ^ M) (restricts : h ⊆ g) : PreservesSatisfaction M M h := by
  intro word wf index inside args tuple images applies
  obtain ⟨relative, compiled⟩ := relativizedWord_exists word
  have natural := (wf.2.2 index inside).1
  have argsNat : lh args ∈ (ω : V) := tuple.2.1.symm ▸ natural
  have imageTuple : Tuple M images (nodeArity word index) :=
    ⟨applies.sequence, applies.length.trans tuple.2.1, applies.range_subset valid⟩
  obtain ⟨longer, withArg⟩ := prepends_exists M args argsNat
  obtain ⟨image, withImage⟩ := prepends_exists M images (applies.length.symm ▸ argsNat)
  have lifted := withArg.tuple ⟨tuple.1, tuple.2.1, subset_trans tuple.2.2 insideD⟩ natural source
  rw [← compiled.arity inside] at lifted
  have agrees : ReadsTuple g args images :=
    ⟨applies.sequence, applies.length, fun i hi => restricts _ (applies.each i hi)⟩
  have step := preserves relative (compiled.wellFormed wf) index (compiled.length.symm ▸ inside)
    longer lifted image (agrees.prepend argsNat fixed withArg withImage)
  exact (relativized_satisfaction transitive insideD source wf compiled inside tuple withArg).trans
    (step.trans (relativized_satisfaction transitive insideT target wf compiled inside imageTuple withImage).symm)

/-- Restrict an internally elementary graph to a common transitive
member fixed by the graph. The two ambient stages may differ. -/
theorem fixed_transitive_restriction {D T M g : V} (fn : g ∈ T ^ D) (preserves : PreservesSatisfaction D T g)
    (transitiveD : IsTransitive D) (transitiveT : IsTransitive T) (transitiveM : IsTransitive M)
    (inD : M ∈ D) (fixed : ⟨M, M⟩ₖ ∈ g) :
    ∃ h ∈ M ^ M, (∀ x ∈ M, ∀ y, ⟨x, y⟩ₖ ∈ h ↔ ⟨x, y⟩ₖ ∈ g) ∧ PreservesSatisfaction M M h := by
  have inT : M ∈ T := (mem_of_mem_functions fn fixed).2
  have inDSub := transitiveD.transitive M inD
  have inTSub := transitiveT.transitive M inT
  let h := g ∩ (M ×ˢ M)
  have sub : h ⊆ g := fun _ edge => (mem_inter_iff.mp edge).1
  have existsEntry (x : V) (inside : x ∈ M) : ∃ y, ⟨x, y⟩ₖ ∈ h := by
    obtain ⟨y, hy, entry⟩ := exists_of_mem_function fn x (inDSub x inside)
    let args : Fin 2 → StagePoint D := ![⟨x, inDSub x inside⟩, ⟨M, inD⟩]
    let images : Fin 2 → StagePoint T := ![⟨y, hy⟩, ⟨M, inT⟩]
    have reads (i : Fin 2) : ⟨(args i).val, (images i).val⟩ₖ ∈ g := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact entry
      · exact fixed
    have law := preserves.eval_iff “x M. x ∈ M” args images reads
    change (args 0).val ∈ (args 1).val ↔ (images 0).val ∈ (images 1).val at law
    exact ⟨y, mem_inter_iff.mpr ⟨entry, mem_prod_iff.mpr ⟨x, inside, y, law.mp inside, rfl⟩⟩⟩
  have valid : h ∈ M ^ M := by
    apply mem_function.intro (fun _ edge => (mem_inter_iff.mp edge).2)
    intro x inside
    obtain ⟨y, entry⟩ := existsEntry x inside
    refine ⟨y, entry, fun z other => ?_⟩
    exact (exists_unique_of_mem_function fn x (inDSub x inside)).unique (sub _ other) (sub _ entry)
  refine ⟨h, valid, ?_, preserves.restrict transitiveM inD inT inDSub inTSub fixed valid sub⟩
  intro x inside y
  refine ⟨sub _, fun mapped => ?_⟩
  obtain ⟨z, edge⟩ := existsEntry x inside
  have agrees := (exists_unique_of_mem_function fn x (inDSub x inside)).unique mapped (sub _ edge)
  exact agrees.symm ▸ edge

end OpenTuring.SetTheory.Classes
