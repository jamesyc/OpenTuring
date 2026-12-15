module
public import OpenTuring.FirstOrder.InternalProof.ConjunctionInversion
public import OpenTuring.FirstOrder.InternalProof.UniversalInversion

/-! # Internal cut reduction

Inversion preserves the permitted cut degree. A positive cut is then reduced
by definable induction on the right proof height. Principal disjunction and
existential cases use strictly smaller formula cuts. Negation symmetry covers
the other polarity. Every conclusion contains an actual internal proof code.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem positive_cut_height {bound height d p leftContext rightContext : V}
    (proof : HasHeight (∅ : Theory L) (CutAllowed L bound) height d)
    (formula : IsFormula L p) (positive : Positive p)
    (degree : formulaComplexity L p ≤ bound)
    (leftProof : DerivableBelow (∅ : Theory L) bound (insert p leftContext))
    (leftValid : IsFormulaSet L leftContext) (rightValid : IsFormulaSet L rightContext)
    (sub : fstIdx d ⊆ insert (neg L p) rightContext) :
    DerivableBelow (∅ : Theory L) bound (leftContext ∪ rightContext) := by
  let := cutAllowed_defined (V := V) (L := L)
  have allowedDefined : ℒₒᵣ-predicate (CutAllowed L bound) := by definability
  let := hasHeight_defined (T := (∅ : Theory L)) allowedDefined
  let := derivableBelow_defined (T := (∅ : Theory L)) (V := V)
  have predicate : ℒₒᵣ-predicate (fun height : V => ∀ d p leftContext rightContext,
      HasHeight (∅ : Theory L) (CutAllowed L bound) height d →
      IsFormula L p → Positive p → formulaComplexity L p ≤ bound →
      DerivableBelow (∅ : Theory L) bound (insert p leftContext) →
      IsFormulaSet L leftContext → IsFormulaSet L rightContext →
      fstIdx d ⊆ insert (neg L p) rightContext →
      DerivableBelow (∅ : Theory L) bound (leftContext ∪ rightContext)) := by definability
  apply OpenTuring.ArithmeticModel.order_induction predicate ?_ height d p leftContext rightContext
    proof formula positive degree leftProof leftValid rightValid sub
  intro height ih d p leftContext rightContext proof formula positive degree leftProof
    leftValid rightValid sub
  have target := Contexts.union_valid leftValid rightValid
  have negative : ¬Positive (neg L p) := fun h =>
    (positive_neg_iff formula.isUFormula).mp h positive
  have close (member : p ∈ rightContext) :
      DerivableBelow (∅ : Theory L) bound (leftContext ∪ rightContext) := by
    apply DerivableBelow.weaken target ?_ leftProof
    intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · exact mem_cup_iff.mpr (Or.inr member)
    · exact mem_cup_iff.mpr (Or.inl hx)
  have permitted := proof.allowed
  rcases proof.rule with ⟨valid,
    (⟨s,a,rfl,ha,hn⟩ | ⟨s,rfl,ha⟩ | ⟨s,a,b,da,db,rfl,ha,hda,hdb⟩ |
    ⟨s,a,b,d,rfl,ha,hd⟩ | ⟨s,a,d,rfl,ha,hd⟩ | ⟨s,a,t,d,rfl,ha,ht,hd⟩ |
    ⟨s,d,rfl,childSub,hd⟩ | ⟨s,d,rfl,eq,hd⟩ | ⟨s,a,d₁,d₂,rfl,h₁,h₂⟩ |
    ⟨s,a,rfl,ha,mem⟩)⟩
  · simp only [fstIdx_axL] at valid sub
    by_cases same : a = neg L p
    · have member : p ∈ s := by simpa only [same,formula.isUFormula.neg_neg] using hn
      exact close (Contexts.member_of_ne sub member (neg_ne_self formula.isUFormula).symm)
    by_cases dual : neg L a = neg L p
    · have eq : a = p := (neg_inj_iff (valid a ha).isUFormula formula.isUFormula).mp dual
      exact close (Contexts.member_of_ne sub (eq ▸ ha) (neg_ne_self formula.isUFormula).symm)
    exact DerivableBelow.em target
      (mem_cup_iff.mpr (Or.inr (Contexts.member_of_ne sub ha same)))
      (mem_cup_iff.mpr (Or.inr (Contexts.member_of_ne sub hn dual)))
  · simp only [fstIdx_verumIntro] at valid sub
    apply DerivableBelow.verum target
    apply mem_cup_iff.mpr ∘ Or.inr
    exact Contexts.member_of_ne sub ha (by intro eq; apply negative; rw [← eq]; simp)
  · simp only [fstIdx_andIntro] at valid sub
    obtain ⟨hl,smallLeft,pl⟩ := hda.2
    obtain ⟨hr,smallRight,pr⟩ := hdb.2
    have parts := IsSemiformula.and.mp (valid _ ha)
    apply DerivableBelow.conjunction target
      (mem_cup_iff.mpr (Or.inr (Contexts.member_of_ne sub ha
        (by intro eq; apply negative; rw [← eq]; simp))))
    · have reduced := ih hl smallLeft da p leftContext (insert a rightContext) pl formula positive
        degree leftProof leftValid (Contexts.insert_valid parts.1 rightValid) (by
          rw [hda.1]
          exact Contexts.insert_subset sub a)
      simpa only [Contexts.union_insert] using reduced
    · have reduced := ih hr smallRight db p leftContext (insert b rightContext) pr formula positive
        degree leftProof leftValid (Contexts.insert_valid parts.2 rightValid) (by
          rw [hdb.1]
          exact Contexts.insert_subset sub b)
      simpa only [Contexts.union_insert] using reduced
  · simp only [fstIdx_orIntro] at valid sub
    obtain ⟨hc,small,childProof⟩ := hd.2
    have parts := IsSemiformula.or.mp (valid _ ha)
    have reduced := ih hc small d p leftContext (insert a (insert b rightContext)) childProof
      formula positive degree leftProof leftValid (by simp [parts.1,parts.2,rightValid]) (by
        rw [hd.1]
        exact Contexts.insert_subset (Contexts.insert_subset sub b) a)
    have expanded : DerivableBelow (∅ : Theory L) bound
        (insert a (insert b (leftContext ∪ rightContext))) := by
      simpa only [Contexts.union_insert] using reduced
    by_cases same : a ^⋎ b = neg L p
    · have shape : p = neg L a ^⋏ neg L b := by
        simpa only [neg_or parts.1.isUFormula parts.2.isUFormula,formula.isUFormula.neg_neg] using
          (congrArg (neg L) same).symm
      have sides := (show DerivableBelow (∅ : Theory L) bound
        (insert (neg L a ^⋏ neg L b) leftContext) from by simpa only [shape] using leftProof).invert_conjunction
      have negativeA : DerivableBelow (∅ : Theory L) bound (insert (neg L a) (leftContext ∪ rightContext)) := by
        simpa only [Contexts.insert_union] using Contexts.weaken_left sides.1 rightValid
      have negativeB : DerivableBelow (∅ : Theory L) bound (insert (neg L b) (leftContext ∪ rightContext)) := by
        simpa only [Contexts.insert_union] using Contexts.weaken_left sides.2 rightValid
      have maxSmall : max (formulaComplexity L a) (formulaComplexity L b) < bound := by
        apply lt_of_lt_of_le (show max (formulaComplexity L a) (formulaComplexity L b) <
          max (formulaComplexity L a) (formulaComplexity L b)+1 from by simp)
        simpa only [shape,formulaComplexity_and parts.1.neg.isUFormula parts.2.neg.isUFormula,
          formulaComplexity_neg parts.1.isUFormula,formulaComplexity_neg parts.2.isUFormula] using degree
      have withoutA : DerivableBelow (∅ : Theory L) bound (insert b (leftContext ∪ rightContext)) := by
        apply DerivableBelow.cut (Contexts.insert_valid parts.2 target)
          (lt_of_le_of_lt (le_max_left _ _) maxSmall) expanded
        apply DerivableBelow.weaken (by simp [parts.1.neg,parts.2,target]) ?_ negativeA
        intro x hx
        rcases mem_bitInsert_iff.mp hx with rfl | hx
        · simp
        · exact mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inr hx)))
      exact DerivableBelow.cut target (lt_of_le_of_lt (le_max_right _ _) maxSmall) withoutA negativeB
    · exact DerivableBelow.disjunction target
        (mem_cup_iff.mpr (Or.inr (Contexts.member_of_ne sub ha same))) expanded
  · simp only [fstIdx_allIntro] at valid sub
    obtain ⟨hc,small,childProof⟩ := hd.2
    have matrix : IsSemiformula L 1 a := by simpa using valid _ ha
    apply DerivableBelow.universal target
      (mem_cup_iff.mpr (Or.inr (Contexts.member_of_ne sub ha
        (by intro eq; apply negative; rw [← eq]; simp))))
    have shiftedLeft : DerivableBelow (∅ : Theory L) bound
        (insert (shift L p) (setShift L leftContext)) := by
      simpa only [mem_setShift_insert] using leftProof.shift
    have reduced := ih hc small d (shift L p) (setShift L leftContext)
      (insert (free L a) (setShift L rightContext)) childProof formula.shift
      ((positive_shift_iff formula.isUFormula).mpr positive)
      (by simpa only [formulaComplexity_shift formula.isUFormula] using degree)
      shiftedLeft leftValid.setShift (by simp [matrix.free,rightValid.setShift]) (by
        rw [hd.1,← shift_neg formula]
        exact Contexts.insert_subset (Contexts.shift_subset sub) (free L a))
    simpa only [Contexts.union_insert,mem_setShift_union] using reduced
  · simp only [fstIdx_exsIntro] at valid sub
    obtain ⟨hc,small,childProof⟩ := hd.2
    have matrix : IsSemiformula L 1 a := by simpa using valid _ ha
    have instanceFormed := IsSemiformula.substs1 ht matrix
    have reduced := ih hc small d p leftContext (insert (substs1 L t a) rightContext) childProof
      formula positive degree leftProof leftValid (Contexts.insert_valid instanceFormed rightValid) (by
        rw [hd.1]
        exact Contexts.insert_subset sub (substs1 L t a))
    have expanded : DerivableBelow (∅ : Theory L) bound
        (insert (substs1 L t a) (leftContext ∪ rightContext)) := by
      simpa only [Contexts.union_insert] using reduced
    by_cases same : ^∃ a = neg L p
    · have shape : p = ^∀ (neg L a) := by
        simpa only [neg_ex matrix.isUFormula,formula.isUFormula.neg_neg] using
          (congrArg (neg L) same).symm
      have inverted := (show DerivableBelow (∅ : Theory L) bound
        (insert (^∀ (neg L a)) leftContext) from by simpa only [shape] using leftProof).invert_universal ht
      have dual : DerivableBelow (∅ : Theory L) bound
          (insert (neg L (substs1 L t a)) (leftContext ∪ rightContext)) := by
        simpa only [Contexts.insert_union,substs1_neg matrix ht] using
          Contexts.weaken_left inverted rightValid
      have smallDegree : formulaComplexity L a < bound := by
        apply lt_of_lt_of_le (show formulaComplexity L a < formulaComplexity L a+1 from by simp)
        simpa only [shape,formulaComplexity_all matrix.neg.isUFormula,
          formulaComplexity_neg matrix.isUFormula] using degree
      apply DerivableBelow.cut target ?_ expanded dual
      simpa only [fomulaComplexity_substs1 matrix ht] using smallDegree
    · exact DerivableBelow.existential target
        (mem_cup_iff.mpr (Or.inr (Contexts.member_of_ne sub ha same))) ht expanded
  · simp only [fstIdx_wkRule] at valid sub
    obtain ⟨hc,small,childProof⟩ := hd
    exact ih hc small d p leftContext rightContext childProof formula positive degree leftProof
      leftValid rightValid (fun _ mem => sub (childSub mem))
  · simp only [fstIdx_shiftRule] at valid sub
    obtain ⟨hc,small,childProof⟩ := hd
    obtain ⟨e,seq,shifted⟩ := InternalFreeSubstitution.derivableAt_shift
      (show DerivableAt (∅ : Theory L) bound hc (fstIdx d) from ⟨d,rfl,childProof⟩)
    exact ih hc small e p leftContext rightContext shifted formula positive degree leftProof
      leftValid rightValid (by simpa only [seq,← eq] using sub)
  · simp only [fstIdx_cutRule] at valid sub
    obtain ⟨hl,smallLeft,pl⟩ := h₁.2
    obtain ⟨hr,smallRight,pr⟩ := h₂.2
    have matrix : IsFormula L a := by
      have source : IsFormulaSet L (insert a s) := by
        simpa only [h₁.1] using pl.derivation.isFormulaSet
      exact source a (by simp)
    apply DerivableBelow.cut target ((CutAllowed.cut _ _ _ _ _).mp permitted)
    · have reduced := ih hl smallLeft d₁ p leftContext (insert a rightContext) pl formula positive
        degree leftProof leftValid (Contexts.insert_valid matrix rightValid) (by
          rw [h₁.1]
          exact Contexts.insert_subset sub a)
      simpa only [Contexts.union_insert] using reduced
    · have reduced := ih hr smallRight d₂ p leftContext (insert (neg L a) rightContext) pr
        formula positive degree leftProof leftValid (Contexts.insert_valid matrix.neg rightValid) (by
          rw [h₂.1]
          exact Contexts.insert_subset sub (neg L a))
      simpa only [Contexts.union_insert] using reduced
  · have impossible : False := by
      change V ⊧/![a] (⊥ : Semisentence ℒₒᵣ 1) at mem
      simpa using mem
    exact impossible.elim

theorem DerivableBelow.cut_contexts {bound p leftContext rightContext : V}
    (degree : formulaComplexity L p ≤ bound)
    (left : DerivableBelow (∅ : Theory L) bound (insert p leftContext))
    (right : DerivableBelow (∅ : Theory L) bound (insert (neg L p) rightContext)) :
    DerivableBelow (∅ : Theory L) bound (leftContext ∪ rightContext) := by
  have leftData := IsFormulaSet.insert_iff.mp left.valid
  have rightData := IsFormulaSet.insert_iff.mp right.valid
  by_cases positive : Positive p
  · obtain ⟨height,d,seq,proof⟩ := DerivableAt.of_below right
    exact positive_cut_height proof leftData.1 positive degree left leftData.2 rightData.2 (by rw [seq])
  · obtain ⟨height,d,seq,proof⟩ := DerivableAt.of_below left
    have reversed := positive_cut_height proof rightData.1
      ((positive_neg_iff leftData.1.isUFormula).mpr positive)
      (by simpa only [formulaComplexity_neg leftData.1.isUFormula] using degree) right rightData.2 leftData.2 (by
        rw [seq,leftData.1.isUFormula.neg_neg])
    simpa only [Contexts.union_comm rightContext leftContext] using reversed

/-- A cut at the current degree bound can be eliminated while retaining only
cuts of strictly smaller degree. -/
theorem DerivableBelow.cut_admissible {bound p context : V}
    (degree : formulaComplexity L p ≤ bound)
    (left : DerivableBelow (∅ : Theory L) bound (insert p context))
    (right : DerivableBelow (∅ : Theory L) bound (insert (neg L p) context)) :
    DerivableBelow (∅ : Theory L) bound context := by
  apply DerivableBelow.weaken (IsFormulaSet.insert_iff.mp left.valid).2 ?_
    (DerivableBelow.cut_contexts degree left right)
  intro x member
  exact (mem_cup_iff.mp member).elim id id

end OpenTuring.FirstOrder.InternalProof
