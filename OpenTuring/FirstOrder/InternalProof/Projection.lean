module
public import OpenTuring.FirstOrder.InternalProof.Contexts

/-! Inverting a conjunction or a universal quantifier in an internal proof.
The induction ranges over heights in the PA model, not over external proof
trees. Its conclusion retains the cut bound but need not retain the height. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem substs1_neg {p t : V} (matrix : IsSemiformula L 1 p) (term : IsTerm L t) :
    substs1 L t (neg L p) = neg L (substs1 L t p) :=
  substs_neg matrix (IsSemitermVec.singleton.mpr term)

theorem shift_substs1 {p t : V} (matrix : IsSemiformula L 1 p) (term : IsTerm L t) :
    shift L (substs1 L t p) = substs1 L (termShift L t) (shift L p) := by
  unfold substs1
  rw [shift_substs matrix (IsSemitermVec.singleton.mpr term),termShiftVec_cons₁ term.isUTerm]

/-- Select a conjunct or instantiate a universal matrix at a term. -/
def Projects (L : Language) [L.Encodable] [L.LORDefinable] (w r : V) : Prop :=
  (∃ p q, IsFormula L p ∧ IsFormula L q ∧ w = p ^⋏ q ∧ (r = p ∨ r = q)) ∨
  (∃ p t, IsSemiformula L 1 p ∧ IsTerm L t ∧ w = ^∀ p ∧ r = substs1 L t p)

namespace Projects
variable {w r : V}

theorem valid (h : Projects L w r) : IsFormula L w ∧ IsFormula L r := by
  rcases h with ⟨p,q,hp,hq,rfl,choice⟩ | ⟨p,t,hp,ht,rfl,rfl⟩
  · exact ⟨IsSemiformula.and.mpr ⟨hp,hq⟩,by rcases choice with rfl | rfl <;> assumption⟩
  · exact ⟨by simpa using hp,IsSemiformula.substs1 ht hp⟩

theorem shifted (h : Projects L w r) : Projects L (shift L w) (shift L r) := by
  rcases h with ⟨p,q,hp,hq,rfl,choice⟩ | ⟨p,t,hp,ht,rfl,rfl⟩
  · exact .inl ⟨_,_,hp.shift,hq.shift,shift_and hp.isUFormula hq.isUFormula,
      choice.imp (congrArg (shift L)) (congrArg (shift L))⟩
  · exact .inr ⟨_,_,hp.shift,ht.termShift,shift_all hp.isUFormula,shift_substs1 hp ht⟩

theorem positive (h : Projects L w r) : Positive w := by
  rcases h with ⟨_,_,_,_,rfl,_⟩ | ⟨_,_,_,_,rfl,_⟩ <;> simp

end Projects

theorem projection_inversion_height {bound height d w selected context : V}
    (proof : HasHeight (∅ : Theory L) (CutAllowed L bound) height d)
    (projection : Projects L w selected)
    (formed : IsFormulaSet L context) (sub : fstIdx d ⊆ insert w context) :
    DerivableBelow (∅ : Theory L) bound (insert selected context) := by
  let := cutAllowed_defined (V := V) (L := L)
  have allowedDefined : ℒₒᵣ-predicate (CutAllowed L bound) := by definability
  let := hasHeight_defined (T := (∅ : Theory L)) allowedDefined
  let := derivableBelow_defined (T := (∅ : Theory L)) (V := V)
  have predicate : ℒₒᵣ-predicate (fun height : V => ∀ d w selected context,
      HasHeight (∅ : Theory L) (CutAllowed L bound) height d →
      Projects L w selected → IsFormulaSet L context → fstIdx d ⊆ insert w context →
      DerivableBelow (∅ : Theory L) bound (insert selected context)) := by
    unfold Projects
    definability
  apply OpenTuring.ArithmeticModel.order_induction predicate ?_ height d w selected context
    proof projection formed sub
  intro height ih d w selected context proof projection formed sub
  have target := Contexts.insert_valid projection.valid.2 formed
  have positive := projection.positive
  have child {e h a : V} (small : h < height)
      (premise : HasHeight (∅ : Theory L) (CutAllowed L bound) h e)
      (seq : fstIdx e = insert a (fstIdx d)) (valid : IsFormula L a) :
      DerivableBelow (∅ : Theory L) bound (insert a (insert selected context)) := by
    have inverted := ih h small e w selected (insert a context) premise projection
      (Contexts.insert_valid valid formed) (by rw [seq]; exact Contexts.insert_subset sub a)
    simpa only [Contexts.insert_comm selected a] using inverted
  have permitted := proof.allowed
  rcases proof.rule with ⟨valid,
    (⟨s,a,rfl,ha,hn⟩ | ⟨s,rfl,ha⟩ | ⟨s,a,b,da,db,rfl,ha,hda,hdb⟩ |
    ⟨s,a,b,d,rfl,ha,hd⟩ | ⟨s,a,d,rfl,ha,hd⟩ | ⟨s,a,t,d,rfl,ha,ht,hd⟩ |
    ⟨s,d,rfl,childSub,hd⟩ | ⟨s,d,rfl,eq,hd⟩ | ⟨s,a,d₁,d₂,rfl,h₁,h₂⟩ |
    ⟨s,a,rfl,ha,mem⟩)⟩
  · simp only [fstIdx_axL] at valid sub
    apply Contexts.replace_identity valid target projection.valid.1 sub ha hn
    intro dual
    rcases projection with ⟨p,q,left,right,rfl,choice⟩ | ⟨p,t,matrix,term,rfl,rfl⟩
    · rw [neg_and left.isUFormula right.isUFormula] at dual
      apply DerivableBelow.disjunction target (mem_bitInsert_iff.mpr (Or.inr dual))
      rcases choice with rfl | rfl
      all_goals exact DerivableBelow.em (by simp [left,right,formed]) (p := selected) (by simp) (by simp)
    · rw [neg_all matrix.isUFormula] at dual
      apply DerivableBelow.existential target (mem_bitInsert_iff.mpr (Or.inr dual)) term
      rw [substs1_neg matrix term]
      exact DerivableBelow.em (by simp [IsSemiformula.substs1 term matrix,formed])
        (p := substs1 L t p) (by simp) (by simp)
  · simp only [fstIdx_verumIntro] at valid sub
    apply DerivableBelow.verum target
    apply mem_bitInsert_iff.mpr ∘ Or.inr
    apply Contexts.member_of_ne sub ha
    rcases projection with ⟨_,_,_,_,rfl,_⟩ | ⟨_,_,_,_,rfl,_⟩ <;> simp [qqVerum,qqAnd,qqAll]
  · simp only [fstIdx_andIntro] at valid sub
    obtain ⟨hl,smallLeft,leftProof⟩ := hda.2
    obtain ⟨hr,smallRight,rightProof⟩ := hdb.2
    have parts := IsSemiformula.and.mp (valid _ ha)
    have l := child smallLeft leftProof (by simpa using hda.1) parts.1
    have r := child smallRight rightProof (by simpa using hdb.1) parts.2
    by_cases same : a ^⋏ b = w
    · rcases projection with ⟨p,q,_,_,rfl,choice⟩ | ⟨p,t,_,_,rfl,_⟩
      · obtain ⟨rfl,rfl⟩ := (qqAnd_inj _ _ _ _).mp same
        rcases choice with rfl | rfl
        · simpa only [Contexts.insert_idem] using l
        · simpa only [Contexts.insert_idem] using r
      · simp [qqAnd,qqAll] at same
    · exact DerivableBelow.conjunction target
        (mem_bitInsert_iff.mpr (Or.inr (Contexts.member_of_ne sub ha same))) l r
  · simp only [fstIdx_orIntro] at valid sub
    obtain ⟨hc,small,childProof⟩ := hd.2
    have parts := IsSemiformula.or.mp (valid _ ha)
    apply DerivableBelow.disjunction target
      (mem_bitInsert_iff.mpr (Or.inr (Contexts.member_of_ne sub ha
        (by intro eq; rw [←eq] at positive; simp at positive))))
    have inverted := ih hc small d w selected (insert a (insert b context)) childProof
      projection (by simp [parts.1,parts.2,formed]) (by
        rw [hd.1]
        exact Contexts.insert_subset (Contexts.insert_subset sub b) a)
    simpa only [Contexts.insert_comm selected a,Contexts.insert_comm selected b] using inverted
  · simp only [fstIdx_allIntro] at valid sub
    obtain ⟨hc,small,childProof⟩ := hd.2
    have matrix : IsSemiformula L 1 a := by simpa using valid _ ha
    have under {r : V} (proj : Projects L (shift L w) r) :
        DerivableBelow (∅ : Theory L) bound (insert r (insert (free L a) (setShift L context))) :=
      ih hc small d _ _ _ childProof proj (by simp [matrix.free,formed.setShift]) (by
        rw [hd.1]
        exact Contexts.insert_subset (Contexts.shift_subset sub) (free L a))
    by_cases same : ^∀ a = w
    · subst w
      rcases projection with ⟨p,q,_,_,bad,_⟩ | ⟨p,t,_,term,eq,rfl⟩
      · simp [qqAnd,qqAll] at bad
      have sameBody := (qqAll_inj _ _).mp eq
      subst p
      -- Re-select the fresh eigenparameter before eliminating it. Merely
      -- shifting the original witness would not discharge the premise.
      have inverted := under (r := free L a)
        (.inr ⟨_,^&0,matrix.shift,by simp,shift_all matrix.isUFormula,rfl⟩)
      have one : DerivableBelow (∅ : Theory L) bound (insert (free L a) (setShift L context)) := by
        simpa only [Contexts.insert_idem] using inverted
      have instantiated := one.substitute (values := t ∷ 0) (offset := 0) (by simp [term])
      simpa only [InternalFreeSubstitution.sequent_insert,
        InternalFreeSubstitution.formula_instantiate_free term matrix,
        InternalFreeSubstitution.sequent_of_shift_cons _ _ _ formed,
        InternalFreeSubstitution.sequent_identity formed] using instantiated
    · apply DerivableBelow.universal target
        (mem_bitInsert_iff.mpr (Or.inr (Contexts.member_of_ne sub ha same)))
      simpa only [mem_setShift_insert,Contexts.insert_comm (shift L selected) (free L a)] using
        under projection.shifted
  · simp only [fstIdx_exsIntro] at valid sub
    obtain ⟨hc,small,childProof⟩ := hd.2
    have matrix : IsSemiformula L 1 a := by simpa using valid _ ha
    apply DerivableBelow.existential target
      (mem_bitInsert_iff.mpr (Or.inr (Contexts.member_of_ne sub ha
        (by intro eq; rw [←eq] at positive; simp at positive)))) ht
    exact child small childProof (by simpa using hd.1) (IsSemiformula.substs1 ht matrix)
  · simp only [fstIdx_wkRule] at valid sub
    obtain ⟨hc,small,childProof⟩ := hd
    exact ih hc small d w selected context childProof projection formed
      (fun _ mem => sub (childSub mem))
  · simp only [fstIdx_shiftRule] at valid sub
    obtain ⟨hc,small,childProof⟩ := hd
    obtain ⟨e,seq,shifted⟩ := InternalFreeSubstitution.derivableAt_shift
      (show DerivableAt (∅ : Theory L) bound hc (fstIdx d) from ⟨d,rfl,childProof⟩)
    exact ih hc small e w selected context shifted projection formed (by
      simpa only [seq,← eq] using sub)
  · simp only [fstIdx_cutRule] at valid sub
    obtain ⟨hl,smallLeft,leftProof⟩ := h₁.2
    obtain ⟨hr,smallRight,rightProof⟩ := h₂.2
    have matrix : IsFormula L a := by
      have source : IsFormulaSet L (insert a s) := by
        simpa only [h₁.1] using leftProof.derivation.isFormulaSet
      exact source a (by simp)
    apply DerivableBelow.cut target ((CutAllowed.cut _ _ _ _ _).mp permitted)
    · exact child smallLeft leftProof (by simpa using h₁.1) matrix
    · exact child smallRight rightProof (by simpa using h₂.1) matrix.neg
  · have impossible : False := by
      change V ⊧/![a] (⊥ : Semisentence ℒₒᵣ 1) at mem
      simp at mem
    exact impossible.elim

end OpenTuring.FirstOrder.InternalProof
