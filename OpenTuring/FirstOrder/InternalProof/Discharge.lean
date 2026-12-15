module
public import OpenTuring.Arithmetic.ProofInduction

/-! # Discharging nonlogical axioms into an internal sequent

A coded context fixed by the free-variable shift can be carried through every
rule. If it contains each source axiom's dual, the resulting derivation uses
only logical rules, and is valid over any chosen target theory.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {T U : Theory L} [T.Δ₁] [U.Δ₁]

private theorem insert_union (p s context : V) :
    insert p s ∪ context = insert p (s ∪ context) := by
  apply mem_ext
  intro x
  simp only [mem_cup_iff,mem_bitInsert_iff]
  tauto

/-- Discharge every nonlogical leaf of an actual internal derivation. This is
uniform over nonstandard proof codes and internally finite closed contexts. -/
theorem discharge {context d : V} (formed : IsFormulaSet L context)
    (closed : setShift L context = context)
    (axioms : ∀ p ∈ T.Δ₁Class (V := V), neg L p ∈ context)
    (proof : Derivation T d) : Derivable U (fstIdx d ∪ context) := by
  have predicate : ℒₒᵣ-predicate (fun d : V => Derivable U (fstIdx d ∪ context)) := by
    definability
  apply OpenTuring.ArithmeticModel.derivation_induction predicate proof
  · intro s hs p hp hn
    simp only [fstIdx_axL]
    exact Derivable.em (IsFormulaSet.union.mpr ⟨hs,formed⟩) p
      (mem_cup_iff.mpr (Or.inl hp)) (mem_cup_iff.mpr (Or.inl hn))
  · intro s hs hp
    simp only [fstIdx_verumIntro]
    exact Derivable.verum (IsFormulaSet.union.mpr ⟨hs,formed⟩)
      (mem_cup_iff.mpr (Or.inl hp))
  · intro s hs p q left right principal sl sr ihl ihr
    simp only [fstIdx_andIntro]
    apply Derivable.and_m (mem_cup_iff.mpr (Or.inl principal))
    · simpa only [sl.1,insert_union] using ihl
    · simpa only [sr.1,insert_union] using ihr
  · intro s hs p q child principal seq ih
    simp only [fstIdx_orIntro]
    apply Derivable.or_m (mem_cup_iff.mpr (Or.inl principal))
    simpa only [seq.1,insert_union] using ih
  · intro s hs p child principal seq ih
    simp only [fstIdx_allIntro]
    apply Derivable.all_m (mem_cup_iff.mpr (Or.inl principal))
    simpa only [seq.1,insert_union,mem_setShift_union,closed] using ih
  · intro s hs p term child principal ht seq ih
    simp only [fstIdx_exsIntro]
    apply Derivable.ex_m (mem_cup_iff.mpr (Or.inl principal)) ht
    simpa only [seq.1,insert_union] using ih
  · intro s hs child sub _ ih
    simp only [fstIdx_wkRule]
    apply Derivable.wk (IsFormulaSet.union.mpr ⟨hs,formed⟩) ?_ ih
    intro p hp
    rcases mem_cup_iff.mp hp with hp | hp
    · exact mem_cup_iff.mpr (Or.inl (sub hp))
    · exact mem_cup_iff.mpr (Or.inr hp)
  · intro s hs child seq _ ih
    simp only [fstIdx_shiftRule,seq]
    simpa only [mem_setShift_union,closed] using Derivable.shift ih
  · intro s hs p left right sl sr ihl ihr
    simp only [fstIdx_cutRule]
    apply Derivable.cut p
    · simpa only [sl.1,insert_union] using ihl
    · simpa only [sr.1,insert_union] using ihr
  · intro s hs p hp axiom_mem
    simp only [fstIdx_axm]
    exact Derivable.em (IsFormulaSet.union.mpr ⟨hs,formed⟩) p
      (mem_cup_iff.mpr (Or.inl hp)) (mem_cup_iff.mpr (Or.inr (axioms p axiom_mem)))

/-- A refutation becomes a logical derivation of the discharged context. The
last falsity literal is removed by an explicit cut against truth. -/
theorem discharge_refutation {context : V} (formed : IsFormulaSet L context)
    (closed : setShift L context = context)
    (axioms : ∀ p ∈ T.Δ₁Class (V := V), neg L p ∈ context)
    (proof : Provable T (^⊥ : V)) : Derivable U context := by
  obtain ⟨d,seq,hd⟩ := proof
  have transferred : Derivable U (fstIdx d ∪ context) := discharge formed closed axioms hd
  have withFalsity : Derivable U (insert ^⊥ context) := by
    apply Derivable.ofSetEq _ transferred
    intro p
    simp only [seq,mem_cup_iff,mem_singleton_iff,mem_bitInsert_iff]
  apply Derivable.cut ^⊥ withFalsity
  exact Derivable.verum (by simp [formed]) (by simp)

end OpenTuring.FirstOrder.InternalProof
