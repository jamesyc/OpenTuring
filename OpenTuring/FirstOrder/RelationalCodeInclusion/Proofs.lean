module
public import OpenTuring.FirstOrder.RelationalCodeInclusion.Rewriting
public import OpenTuring.Logic.ProofTransfer.SequentMap

/-! Transport arbitrary internal derivation codes along a code-preserving
relational inclusion. The caller supplies proofs of the source axioms; all
logical rules are handled by the existing internal sequent induction. -/
@[expose] public section
namespace OpenTuring.FirstOrder.RelationalCodeInclusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Logic.ProofTransfer

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]
variable [RelationalLanguage S V]
variable (relations : ∀ k r : V, S.IsRel k r → T.IsRel k r)

def sequentMap : SequentMap S T V where
  formula _ p := p
  image _ s := s
  definedImage := by definability
  formulaSet := fun _ {_} h => formulaSet relations h
  member := fun _ {_ _} h => h
  insert_iff _ _ _ _ := Iff.rfl
  mono := fun _ {_ _} h => h
  shift_iff := fun _ {_} hs _ => by rw [setShift_eq relations hs]
  truth _ := rfl
  negation := fun _ {_} hp => neg_eq relations hp
  conjunction := fun _ {_ _} _ _ => rfl
  disjunction := fun _ {_ _} _ _ => rfl

variable {sourceTheory : Theory S} [sourceTheory.Δ₁] {targetTheory : Theory T} [targetTheory.Δ₁]
variable (axioms : ∀ p : V, p ∈ sourceTheory.Δ₁Class → Provable targetTheory p)

include axioms in
theorem introRules : IntroRules (sequentMap relations) sourceTheory targetTheory where
  axiom_step _ s p hs hp hA := by
    apply Derivable.wk (formulaSet relations hs) ?_ (axioms p hA)
    intro q hq
    simpa only [mem_singleton_iff.mp hq] using hp
  forall_step _ s p hs hp proof := by
    have valid : IsSemiformula S 1 p := by simpa using IsSemiformula.all.mp (hs _ hp)
    change Derivable targetTheory (insert (free S p) (setShift S s)) at proof
    rw [free_eq relations valid,setShift_eq relations hs] at proof
    exact Derivable.all_m hp proof
  exists_step _ s p t hs hp ht proof := by
    have valid : IsSemiformula S 1 p := by simpa using IsSemiformula.exs.mp (hs _ hp)
    change Derivable targetTheory (insert (substs1 S t p) s) at proof
    rw [substs1_eq relations valid ht.isUTerm] at proof
    exact Derivable.ex_m hp (term ht) proof

include relations axioms in
theorem derivation {d : V} (proof : Derivation sourceTheory d) :
    Derivable targetTheory (fstIdx d) :=
  (sequentMap relations).derivation (introRules relations axioms) proof d (le_refl d)

include relations axioms in
theorem provable {p : V} (proof : Provable sourceTheory p) : Provable targetTheory p := by
  obtain ⟨d,hd⟩ := proof
  have target := derivation relations axioms hd.2
  change Derivable targetTheory {p}
  simpa only [hd.1] using target

end OpenTuring.FirstOrder.RelationalCodeInclusion
