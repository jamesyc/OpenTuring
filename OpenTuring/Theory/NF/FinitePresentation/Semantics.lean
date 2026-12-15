module
public import OpenTuring.Theory.NF.FinitePresentation.Syntax
public import OpenTuring.Theory.NF.FiniteBasis.Comprehension
public import OpenTuring.SetTheory.Membership.CanonicalPairs

/-! The fixed sixteen membership sentences have exactly the NF models.
The reverse implication constructs the elementary operations and invokes the
existing finite-basis comprehension compiler. No schema is assumed of a
model of the finite presentation. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation
open OpenTuring.Logic.Membership
open OpenTuring.Logic.FirstOrder.Internal
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Axioms

variable {V : Type u} {E : V → V → Prop}

theorem valid_of_nf (model : NF.SetModel E) : Theory.AssignmentValid Axiom E :=
  fun p hp => model.assignmentValid p (sub_nf hp)

variable (inhabited : Nonempty V) (valid : Theory.AssignmentValid Axiom E)

include inhabited valid in
theorem extensional : Extensional E := by
  obtain ⟨point⟩ := inhabited
  exact (NF.eval_extensionality (fun _ => point)).mp
    (valid fixedExt (axiom_iff.mpr (.inr (.inl rfl))) (fun _ => point))

include valid in
theorem comprehension_exists (c : Comprehension) (params : Nat → V) :
    ∃ a, ∀ x, E x a ↔ eval E c.body.formula (pushValue params x) :=
  (NF.valid_comprehensionSchema_iff c.parameters c.body.formula).mp
    (valid c.sentence (comprehension_mem c)) params

noncomputable def comprehensionSet (c : Comprehension) (params : Nat → V) : V :=
  (comprehension_exists valid c params).choose

theorem comprehensionSet_spec (c : Comprehension) (params : Nat → V) (x : V) :
    E x (comprehensionSet valid c params) ↔ eval E c.body.formula (pushValue params x) :=
  (comprehension_exists valid c params).choose_spec x

include valid in
theorem pairing : Pairing E := by
  intro x y
  obtain ⟨p,hp⟩ := comprehension_exists valid .unordered (pushValue (fun _ => y) x)
  exact ⟨p,hp⟩

/-- Actual operations obtained from the fixed comprehension instances. -/
noncomputable def finiteBasis : FiniteBasis E where
  nonempty := inhabited
  extensional := extensional inhabited valid
  singleton := (pairing valid).singleton
  unordered := (pairing valid).pair
  inter x y := comprehensionSet valid .intersection (pushValue (fun _ => y) x)
  compl x := comprehensionSet valid .complement (fun _ => x)
  liftPair x := comprehensionSet valid .liftPair (fun _ => x)
  liftSecond x := comprehensionSet valid .liftSecond (fun _ => x)
  liftFirst x := comprehensionSet valid .liftFirst (fun _ => x)
  rightCylinder x := comprehensionSet valid .rightCylinder (fun _ => x)
  allSlice x := comprehensionSet valid .allSlice (fun _ => x)
  converse x := comprehensionSet valid .converse (fun _ => x)
  singletonClass := comprehensionSet valid .singletonClass (fun _ => Classical.choice inhabited)
  subsetRelation := comprehensionSet valid .subsetRelation (fun _ => Classical.choice inhabited)
  mem_singleton := (pairing valid).mem_singleton
  mem_unordered := (pairing valid).mem_pair
  mem_inter x y z := by
    exact comprehensionSet_spec valid .intersection (pushValue (fun _ => y) x) z
  mem_compl x y := by
    exact comprehensionSet_spec valid .complement (fun _ => x) y
  mem_liftPair x p q := by
    change E ((pairing valid).orderedPair ((pairing valid).singleton p) ((pairing valid).singleton q))
        (comprehensionSet valid .liftPair (fun _ => x)) ↔
      E ((pairing valid).orderedPair p q) x
    rw [comprehensionSet_spec valid]
    simp only [Comprehension.body,ScopedFormula.eval_formula_ex,ScopedFormula.eval_formula_both,ScopedFormula.eval_formula_pair,ScopedFormula.eval_formula_orderedPair,ScopedFormula.eval_formula_memAt]
    change (∃ a b sa sb t, Pair E a a sa ∧ Pair E b b sb ∧
      OrderedPair E sa sb ((pairing valid).orderedPair ((pairing valid).singleton p) ((pairing valid).singleton q)) ∧
      OrderedPair E a b t ∧ E t x) ↔ E ((pairing valid).orderedPair p q) x
    simp [and_assoc,
      (pairing valid).singleton_iff_eq (extensional inhabited valid),
      (pairing valid).orderedPair_iff_eq (extensional inhabited valid)]
  mem_liftSecond x p q r := by
    change E ((pairing valid).orderedPair ((pairing valid).singleton ((pairing valid).singleton p))
        ((pairing valid).orderedPair q r))
        (comprehensionSet valid .liftSecond (fun _ => x)) ↔
      E ((pairing valid).orderedPair p r) x
    rw [comprehensionSet_spec valid]
    simp only [Comprehension.body,ScopedFormula.eval_formula_ex,ScopedFormula.eval_formula_both,ScopedFormula.eval_formula_pair,ScopedFormula.eval_formula_orderedPair,ScopedFormula.eval_formula_memAt]
    change (∃ a b c sa ssa bc ac, Pair E a a sa ∧ Pair E sa sa ssa ∧
      OrderedPair E b c bc ∧ OrderedPair E ssa bc
        ((pairing valid).orderedPair ((pairing valid).singleton ((pairing valid).singleton p))
          ((pairing valid).orderedPair q r)) ∧ OrderedPair E a c ac ∧ E ac x) ↔
      E ((pairing valid).orderedPair p r) x
    simp [and_assoc,
      (pairing valid).singleton_iff_eq (extensional inhabited valid),
      (pairing valid).orderedPair_iff_eq (extensional inhabited valid)]
  mem_liftFirst x p q r := by
    change E ((pairing valid).orderedPair ((pairing valid).singleton ((pairing valid).singleton p))
        ((pairing valid).orderedPair q r))
        (comprehensionSet valid .liftFirst (fun _ => x)) ↔
      E ((pairing valid).orderedPair p q) x
    rw [comprehensionSet_spec valid]
    simp only [Comprehension.body,ScopedFormula.eval_formula_ex,ScopedFormula.eval_formula_both,ScopedFormula.eval_formula_pair,ScopedFormula.eval_formula_orderedPair,ScopedFormula.eval_formula_memAt]
    change (∃ a b c sa ssa bc ab, Pair E a a sa ∧ Pair E sa sa ssa ∧
      OrderedPair E b c bc ∧ OrderedPair E ssa bc
        ((pairing valid).orderedPair ((pairing valid).singleton ((pairing valid).singleton p))
          ((pairing valid).orderedPair q r)) ∧ OrderedPair E a b ab ∧ E ab x) ↔
      E ((pairing valid).orderedPair p q) x
    simp [and_assoc,
      (pairing valid).singleton_iff_eq (extensional inhabited valid),
      (pairing valid).orderedPair_iff_eq (extensional inhabited valid)]
  mem_rightCylinder x p := by
    change E p (comprehensionSet valid .rightCylinder (fun _ => x)) ↔
      ∃ q r, p = (pairing valid).orderedPair q r ∧ E r x
    rw [comprehensionSet_spec valid]
    simp only [Comprehension.body,ScopedFormula.eval_formula_ex,ScopedFormula.eval_formula_both,ScopedFormula.eval_formula_orderedPair,ScopedFormula.eval_formula_memAt]
    change (∃ q r, OrderedPair E q r p ∧ E r x) ↔
      ∃ q r, p = (pairing valid).orderedPair q r ∧ E r x
    simp [
      (pairing valid).orderedPair_iff_eq (extensional inhabited valid)]
  mem_allSlice x p := by
    change E p (comprehensionSet valid .allSlice (fun _ => x)) ↔
      ∀ q, E ((pairing valid).orderedPair q ((pairing valid).singleton p)) x
    rw [comprehensionSet_spec valid]
    simp only [Comprehension.body,ScopedFormula.eval_formula_all,ScopedFormula.eval_formula_ex,ScopedFormula.eval_formula_both,ScopedFormula.eval_formula_pair,ScopedFormula.eval_formula_orderedPair,ScopedFormula.eval_formula_memAt]
    change (∀ q, ∃ sp t, Pair E p p sp ∧ OrderedPair E q sp t ∧ E t x) ↔
      ∀ q, E ((pairing valid).orderedPair q ((pairing valid).singleton p)) x
    simp [
      (pairing valid).singleton_iff_eq (extensional inhabited valid),
      (pairing valid).orderedPair_iff_eq (extensional inhabited valid)]
  mem_converse x p q := by
    change E ((pairing valid).orderedPair p q) (comprehensionSet valid .converse (fun _ => x)) ↔
      E ((pairing valid).orderedPair q p) x
    rw [comprehensionSet_spec valid]
    simp only [Comprehension.body,ScopedFormula.eval_formula_ex,ScopedFormula.eval_formula_both,ScopedFormula.eval_formula_orderedPair,ScopedFormula.eval_formula_memAt]
    change (∃ a b t, OrderedPair E a b ((pairing valid).orderedPair p q) ∧
      OrderedPair E b a t ∧ E t x) ↔ E ((pairing valid).orderedPair q p) x
    simp [and_assoc,
      (pairing valid).orderedPair_iff_eq (extensional inhabited valid)]
  mem_singletonClass p := by
    rw [comprehensionSet_spec valid]
    simp only [Comprehension.body,ScopedFormula.eval_formula_ex,ScopedFormula.eval_formula_pair]
    change (∃ q, Pair E q q p) ↔ ∃ q, p = (pairing valid).singleton q
    simp [
      (pairing valid).singleton_iff_eq (extensional inhabited valid)]
  mem_subsetRelation p q := by
    change E ((pairing valid).orderedPair p q)
        (comprehensionSet valid .subsetRelation (fun _ => Classical.choice inhabited)) ↔
      ∀ r, E r p → E r q
    rw [comprehensionSet_spec valid]
    simp only [Comprehension.body,ScopedFormula.eval_formula_ex,ScopedFormula.eval_formula_all,ScopedFormula.eval_formula_both,ScopedFormula.eval_formula_implies,ScopedFormula.eval_formula_orderedPair,ScopedFormula.eval_formula_memAt]
    change (∃ a b, OrderedPair E a b ((pairing valid).orderedPair p q) ∧
      ∀ r, E r a → E r b) ↔ ∀ r, E r p → E r q
    simp [and_assoc,
      (pairing valid).orderedPair_iff_eq (extensional inhabited valid)]

include inhabited valid in
theorem setModel : NF.SetModel E := (finiteBasis inhabited valid).setModel

theorem model_iff : NF.SetModel E ↔ Nonempty V ∧ Theory.AssignmentValid Axiom E :=
  ⟨fun model => ⟨model.nonempty,valid_of_nf model⟩,
    fun ⟨nonempty,satisfies⟩ => setModel nonempty satisfies⟩

end OpenTuring.Theory.NF.FinitePresentation
