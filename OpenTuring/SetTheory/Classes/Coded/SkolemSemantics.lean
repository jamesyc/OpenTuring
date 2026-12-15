module
public import OpenTuring.SetTheory.Classes.Coded.SkolemElementarity
public import OpenTuring.SetTheory.Collapse.Mostowski

/-! External formula readings and represented collapses of the internally
constructed elementary hulls. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Collapse
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def stageInclusion {ambient hull : V} (contained : hull ⊆ ambient) : StagePoint hull → StagePoint ambient :=
  fun x => ⟨x.val, contained x.val x.property⟩

theorem ElementarySubset.eval {ambient hull : V} (elementary : ElementarySubset ambient hull)
    {n : Nat} (formula : SetTheorySemisentence n) (parameters : Fin n → StagePoint hull) :
    formula.Evalb parameters ↔ formula.Evalb (stageInclusion elementary.1 ∘ parameters) := by
  have empty : IsFormulaWord (∅ : V) := by simp [IsFormulaWord]
  obtain ⟨word, index, code⟩ := encode_foundation_formula formula ∅ empty
  obtain ⟨args, reads⟩ := matching_arguments_exist parameters
  have lifted : MatchesArguments args (stageInclusion elementary.1 ∘ parameters) :=
    ⟨⟨reads.tuple.1, reads.tuple.2.1, subset_trans reads.tuple.2.2 elementary.1⟩, reads.reads⟩
  exact (code.evaluates reads).symm.trans
    ((elementary.2 word code.formed index code.indexMem args (code.arity.symm ▸ reads.tuple)).trans
      (code.evaluates lifted))

theorem ElementarySubset.extensional {ambient hull : V}
    (elementary : ElementarySubset ambient hull) (transitive : IsTransitive ambient) :
    InternallyExtensional hull (fun a b : V => a ∈ b) := by
  intro x xIn y yIn agree
  let formula : SetTheorySemisentence 2 := “x y. ∀ z, z ∈ x ↔ z ∈ y”
  let parameters : Fin 2 → StagePoint hull := ![⟨x, xIn⟩, ⟨y, yIn⟩]
  have source : formula.Evalb parameters := by
    change ∀ z : StagePoint hull, _
    intro z
    change (¬z.val ∈ x ∨ z.val ∈ y) ∧ (¬z.val ∈ y ∨ z.val ∈ x)
    have same := agree z.val z.property
    tauto
  have target := (elementary.eval formula parameters).mp source
  have same (z : V) (zIn : z ∈ ambient) : z ∈ x ↔ z ∈ y := by
    have answer := target (⟨z, zIn⟩ : StagePoint ambient)
    change (¬z ∈ x ∨ z ∈ y) ∧ (¬z ∈ y ∨ z ∈ x) at answer
    tauto
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro member
    exact (same z (transitive.transitive x (elementary.1 x xIn) z member)).mp member
  · intro member
    exact (same z (transitive.transitive y (elementary.1 y yIn) z member)).mpr member

theorem membership_internallyWellFounded (source : V) :
    InternallyWellFounded source (fun a b : V => a ∈ b) := by
  intro candidate _ populated
  let _ := populated
  exact SetTheory.foundation candidate

theorem ElementarySubset.collapse_exists {ambient hull : V}
    (elementary : ElementarySubset ambient hull) (transitive : IsTransitive ambient) :
    ∃ values graph, MostowskiCollapse hull (fun a b : V => a ∈ b) values graph :=
  mostowski_collapse hull (fun a b : V => a ∈ b) (by definability)
    (membership_internallyWellFounded hull) (elementary.extensional transitive)

/-- The represented small hull and its collapse are constructed together;
the range is transitive and the map fixes every transitive part of the seed. -/
theorem elementary_hull_collapse_exists (order : DefinableGlobalWellOrder V) {ambient seed k : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) (zero : (∅ : V) ∈ ambient)
    (transitive : IsTransitive ambient) (seedIn : seed ⊆ ambient) (seedSmall : seed ≤# k) :
    ∃ hull values graph, seed ⊆ hull ∧ hull ⊆ ambient ∧ hull ≤# k ∧
      ElementarySubset ambient hull ∧ MostowskiCollapse hull (fun a b : V => a ∈ b) values graph := by
  obtain ⟨hull, seedSubset, hullSubset, small, closed⟩ :=
    skolem_hull_exists order ordinal infinite zero seedIn seedSmall
  have elementary := closed.elementary hullSubset
  obtain ⟨values, graph, collapse⟩ := elementary.collapse_exists transitive
  exact ⟨hull, values, graph, seedSubset, hullSubset, small, elementary, collapse⟩

end OpenTuring.SetTheory.Classes
