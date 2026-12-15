module
public import OpenTuring.FirstOrder.InternalPropositional.Sequents
public import OpenTuring.FirstOrder.InternalHerbrand.Rewriting
public import OpenTuring.FirstOrder.InternalProof.SequentRules

/-! # Transport of actual internal propositional proofs

A shift-invariant atomic assignment replaces every source atom by its target
formula. The proof below constructs the corresponding target derivation by
internal induction on the supplied cut-free proof. Quantifier inferences are
excluded by the quantifier-free conclusion invariant.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalPropositional
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open InternalProof InternalHerbrand

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]

def QuantifierFreeSequent (L : Language) [L.Encodable] [L.LORDefinable] (s : V) : Prop :=
  ∀ p ∈ s, IsQuantifierFree L p

theorem quantifierFreeSequent_defined :
    ℒₒᵣ-predicate (QuantifierFreeSequent (V := V) S) := by
  let := quantifierFree_defined (V := V) (L := S)
  unfold QuantifierFreeSequent
  definability

namespace QuantifierFreeSequent

theorem insert {s p : V} (h : QuantifierFreeSequent S s) (hp : IsQuantifierFree S p) :
    QuantifierFreeSequent S (Insert.insert p s) := by
  intro q mem
  rcases mem_bitInsert_iff.mp mem with rfl | mem
  · exact hp
  · exact h q mem

theorem mono {s t : V} (h : QuantifierFreeSequent S t) (sub : s ⊆ t) :
    QuantifierFreeSequent S s := fun p hp => h p (sub hp)

theorem of_shift {s : V} (formed : IsFormulaSet S s)
    (h : QuantifierFreeSequent S (setShift S s)) : QuantifierFreeSequent S s := by
  intro p hp
  exact (quantifierFree_shift (formed p hp).isUFormula).mp (h _ (shift_mem_setShift hp))

end QuantifierFreeSequent

set_option maxHeartbeats 800000 in
/-- The six possible last rules over an empty theory with no cuts and
a quantifier-free conclusion. Only the sequent predicate needs to be
definable; the rule handlers are external proofs of its closure. -/
theorem cutFree_qf_induction (P : V → Prop) (defined : ℒₒᵣ-predicate P)
    {d : V} (proof : CutFree (∅ : Theory S) d) (shape : QuantifierFreeSequent S (fstIdx d))
    (em : ∀ s, IsFormulaSet S s → ∀ p ∈ s, neg S p ∈ s → P s)
    (top : ∀ s, IsFormulaSet S s → ^⊤ ∈ s → P s)
    (conj : ∀ s, IsFormulaSet S s → ∀ p q, p ^⋏ q ∈ s →
      P (insert p s) → P (insert q s) → P s)
    (disj : ∀ s, IsFormulaSet S s → ∀ p q, p ^⋎ q ∈ s → P (insert p (insert q s)) → P s)
    (weaken : ∀ s, IsFormulaSet S s → ∀ t, t ⊆ s → P t → P s)
    (shift : ∀ s, IsFormulaSet S s → P s → P (setShift S s)) : P (fstIdx d) := by
  have predicate : ℒₒᵣ-predicate (fun d : V => CutFree (∅ : Theory S) d →
      QuantifierFreeSequent S (fstIdx d) → P (fstIdx d)) := by
    let := ranked_defined (V := V) (T := (∅ : Theory S))
    let := quantifierFreeSequent_defined (V := V) (S := S)
    let := defined
    definability
  refine OpenTuring.ArithmeticModel.order_induction predicate (fun d ih proof shape => ?_) d proof shape
  have child {e s : V} (small : e < d) (eq : fstIdx e = s) (h : CutFree (∅ : Theory S) e)
      (qf : QuantifierFreeSequent S s) : P s := by
    rw [← eq] at qf ⊢
    exact ih e small h qf
  rcases Restricted.rule proof with ⟨valid,
    (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,hp⟩ | ⟨s,p,q,dp,dq,rfl,hp,hdp,hdq⟩ |
    ⟨s,p,q,d,rfl,hp,hd⟩ | ⟨s,p,d,rfl,hp,hd⟩ | ⟨s,p,t,d,rfl,hp,ht,hd⟩ |
    ⟨s,d,rfl,sub,hd⟩ | ⟨s,d,rfl,eq,hd⟩ | ⟨s,p,d₁,d₂,rfl,h₁,h₂⟩ |
    ⟨s,p,rfl,hp,mem⟩)⟩
  · simpa only [fstIdx_axL] using em s (by simpa using valid) p hp hn
  · simpa only [fstIdx_verumIntro] using top s (by simpa using valid) hp
  · simp only [fstIdx_andIntro] at valid shape ⊢
    have parts := IsSemiformula.and.mp (valid _ hp)
    have shapes := (quantifierFree_and parts.1.isUFormula parts.2.isUFormula).mp (shape _ hp)
    exact conj s valid p q hp (child (by simp) hdp.1 hdp.2 (shape.insert shapes.1))
      (child (by simp) hdq.1 hdq.2 (shape.insert shapes.2))
  · simp only [fstIdx_orIntro] at valid shape ⊢
    have parts := IsSemiformula.or.mp (valid _ hp)
    have shapes := (quantifierFree_or parts.1.isUFormula parts.2.isUFormula).mp (shape _ hp)
    exact disj s valid p q hp (child (by simp) hd.1 hd.2 ((shape.insert shapes.2).insert shapes.1))
  · simp only [fstIdx_allIntro] at valid shape ⊢
    have formed : IsSemiformula S 1 p := by simpa using valid _ hp
    exact (not_prefix_all formed.isUFormula (shape _ hp).existential).elim
  · simp only [fstIdx_exsIntro] at valid shape ⊢
    have formed : IsSemiformula S 1 p := by simpa using valid _ hp
    have impossible := shape _ hp
    change prefixShape S (^∃ p) = 0 at impossible
    rw [prefixShape_exs formed.isUFormula] at impossible
    exact (existentialShape_ne_zero _ impossible).elim
  · simp only [fstIdx_wkRule] at valid shape ⊢
    exact weaken s valid _ sub (ih d (by simp) hd (shape.mono sub))
  · simp only [fstIdx_shiftRule,eq] at shape ⊢
    have formed := (Ranked.derivation hd).isFormulaSet
    exact shift _ formed (ih d (by simp) hd (QuantifierFreeSequent.of_shift formed shape))
  · exact (Ranked.no_cut proof).elim
  · have impossible : False := by
      change V ⊧/![p] (⊥ : Semisentence ℒₒᵣ 1) at mem
      simp at mem
    exact impossible.elim

namespace AtomAssignment

variable (a : AtomAssignment S T V) (stable : a.ShiftInvariant)
variable (U : Theory T) [U.Δ₁]

include stable in
theorem transport {d : V} (proof : CutFree (∅ : Theory S) d)
    (shape : QuantifierFreeSequent S (fstIdx d)) :
    DerivableBelow U 0 (a.sequent (fstIdx d)) := by
  let := derivableBelow_defined (V := V) (T := U)
  refine cutFree_qf_induction (fun s => DerivableBelow U 0 (a.sequent s))
    (by definability) proof shape ?_ ?_ ?_ ?_ ?_ ?_
  · intro s valid p hp hn
    apply DerivableBelow.em (p := a.formula p) (a.sequent_formed valid) (a.member hp)
    rw [← a.formula_neg (valid p hp).isUFormula]
    exact a.member hn
  · intro s valid hp
    exact DerivableBelow.verum (a.sequent_formed valid) (by simpa using a.member hp)
  · intro s valid p q hp left right
    have parts := IsSemiformula.and.mp (valid _ hp)
    apply DerivableBelow.conjunction (p := a.formula p) (q := a.formula q) (a.sequent_formed valid)
    · rw [← a.formula_and parts.1.isUFormula parts.2.isUFormula]
      exact a.member hp
    · simpa only [a.sequent_insert] using left
    · simpa only [a.sequent_insert] using right
  · intro s valid p q hp premise
    have parts := IsSemiformula.or.mp (valid _ hp)
    apply DerivableBelow.disjunction (p := a.formula p) (q := a.formula q) (a.sequent_formed valid)
    · rw [← a.formula_or parts.1.isUFormula parts.2.isUFormula]
      exact a.member hp
    · simpa only [a.sequent_insert] using premise
  · exact fun _ valid _ sub h => DerivableBelow.weaken (a.sequent_formed valid) (a.sequent_mono sub) h
  · intro s valid h
    simpa only [a.sequent_shift stable valid] using h

include stable in
theorem transport_sequent {s : V} (proof : DerivableBelow (∅ : Theory S) 0 s)
    (shape : QuantifierFreeSequent S s) : DerivableBelow U 0 (a.sequent s) := by
  obtain ⟨d,rfl,proof⟩ := proof
  exact a.transport stable U proof shape

end AtomAssignment
end OpenTuring.FirstOrder.InternalPropositional
