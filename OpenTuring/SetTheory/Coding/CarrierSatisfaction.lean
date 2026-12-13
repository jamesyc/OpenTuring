module
public import OpenTuring.SetTheory.Coding.FiniteFormulaEncoding
public import OpenTuring.SetTheory.Coding.CodedElementarity
public import OpenTuring.SetTheory.Coding.ElementarySets

public section


open OpenTuring.SetTheory.Coding.FormulaWords (readsTupleDef satisfiesDef arityDef formulaWordDef tupleDef)

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At Domain)
open OpenTuring.SetTheory.Coding.SetAssignments
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.OmegaInterpretation (mem_ofNat_iff)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (a b : V) => a ∈ b)

/-- Internal satisfaction for assignments drawn from a specified
subset of the source model. The graph need only act on those entries. -/
@[expose] def PreservesSatisfactionOn (A d target g : V) : Prop :=
  ∀ word, IsFormulaWord word → ∀ i ∈ lh word,
    ∀ args, Tuple A args (nodeArity word i) → ∀ images, ReadsTuple g args images →
      (Satisfies d word i args ↔ Satisfies target word i images)

def preservesSatisfactionOnDef : SetTheorySemisentence 4 :=
  “A D target g. ∀ word, !formulaWordDef word →
    ∀ length, !lh.dfn length word → ∀ index ∈ length,
      ∀ arity, !arityDef arity word index → ∀ args, !tupleDef A args arity →
        ∀ images, !readsTupleDef g args images →
          (!satisfiesDef D word index args ↔ !satisfiesDef target word index images)”

theorem preservesSatisfactionOn_defines :
    Defined (fun v : Fin 4 → V => PreservesSatisfactionOn (v 0) (v 1) (v 2) (v 3))
      preservesSatisfactionOnDef :=
  .mk fun v => by
    simp [preservesSatisfactionOnDef, PreservesSatisfactionOn, formulaWord_defines.iff,
      lh.defined.iff, arity_defines.iff, tuple_defines.iff, readsTuple_defines.iff,
      satisfies_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem partial_preserves_of_inclusion {A d target g whole : V}
    (preserves : PreservesSatisfaction d target whole) (gSub : g ⊆ whole) (aSub : A ⊆ d) :
    PreservesSatisfactionOn A d target g := by
  intro w wf i hi args tuple images reads
  apply preserves w wf i hi args ⟨tuple.1, tuple.2.1, subset_trans tuple.2.2 aSub⟩ images
  refine ⟨reads.sequence, reads.length, fun j hj => ?_⟩
  exact (at_iff_mem_kpair _ _ _).mpr (gSub _ ((at_iff_mem_kpair _ _ _).mp (reads.each j hj)))

/-- Coded satisfaction preserves an ordinary formula under the tuple
of images read from a graph, even between different set domains. -/
theorem formula_eval_of_coded_map_on {A d e g : V} (preserves : PreservesSatisfactionOn A d e g)
    (included : A ⊆ d)
    {n : Nat} (φ : OpenTuring.FirstOrder.MembershipFragment.Formula n) (v : Fin n → Domain E A) (values : Fin n → Domain E e)
    (entries : ∀ i, At E g (v i).val (values i).val) :
    let lift (x : Domain E A) : Domain E d := ⟨x.val, included _ x.property⟩
    φ.eval (domainMem d) (lift ∘ v) ↔ φ.eval (domainMem e) values := by
  let lift (x : Domain E A) : Domain E d := ⟨x.val, included _ x.property⟩
  have empty : IsFormulaWord (∅ : V) := by simp [IsFormulaWord]
  obtain ⟨word, i, encoded⟩ := encode_finite_formula φ ∅ empty
  obtain ⟨args, input⟩ := matching_arguments_exist v
  obtain ⟨images, image⟩ := matching_arguments_exist values
  have reads : ReadsTuple g args images := by
    refine ⟨image.tuple.1, image.tuple.2.1.trans input.tuple.2.1.symm, ?_⟩
    intro j inside
    obtain ⟨slot, rfl⟩ := mem_ofNat_iff.mp (input.tuple.2.1 ▸ inside)
    have first : znth args (slot.val : V) = (v slot.rev).val := by
      simpa only [Fin.rev_rev] using input.reads slot.rev
    have last : znth images (slot.val : V) = (values slot.rev).val := by
      simpa only [Fin.rev_rev] using image.reads slot.rev
    rw [first, last]
    exact entries slot.rev
  have equivalence := preserves word encoded.formed i encoded.indexMem args
    (encoded.arity.symm ▸ input.tuple) images reads
  have lifted : MatchesArguments args (lift ∘ v) :=
    ⟨⟨input.tuple.1, input.tuple.2.1, subset_trans input.tuple.2.2 included⟩, input.reads⟩
  exact (encoded.evaluates lifted).symm.trans (equivalence.trans (encoded.evaluates image))

theorem formula_eval_of_coded_map {d e g : V} (preserves : PreservesSatisfaction d e g)
    {n : Nat} (φ : OpenTuring.FirstOrder.MembershipFragment.Formula n) (v : Fin n → Domain E d) (values : Fin n → Domain E e)
    (entries : ∀ i, At E g (v i).val (values i).val) :
    φ.eval (domainMem d) v ↔ φ.eval (domainMem e) values := by
  exact formula_eval_of_coded_map_on (show PreservesSatisfactionOn d d e g from preserves)
    (subset_refl _) φ v values entries

end OpenTuring.SetTheory
