module
public import OpenTuring.Theory.NF.Axioms
public import OpenTuring.SetTheory.Membership.Relations
public import OpenTuring.Logic.SetSemantics
public import OpenTuring.Logic.Membership.TheorySemantics

/-! The exact semantics of pure NF.
The model fields specify extensionality and precisely stratified
comprehension. No model existence, ZF schema, or additional set-theoretic
axiom is assumed. Singleton and Cantorian constructions are separate clients
of this interface, so this import remains suitable for pure-NF theories. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Axioms
open OpenTuring.SetTheory.Arithmetic

universe u
variable {V : Type u} {E : V → V → Prop}

/-- Extensionality and comprehension for precisely the stratified formulas
of the membership language, on an explicitly nonempty domain. -/
structure SetModel (E : V → V → Prop) : Prop where
  nonempty : Nonempty V
  extensional : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  comprehension : ∀ (p : Formula), Stratified p → ∀ s : Nat → V,
    ∃ a, ∀ x, E x a ↔ eval E p (pushValue s x)

theorem eval_extensionality (s : Nat → V) : eval E fixedExt s ↔
    ∀ a b, (∀ x, E x a ↔ E x b) → a = b := by
  simp only [fixedExt, eval, pushValue]
  exact ⟨fun h a b same => h a b (fun x => (same x).mp) (fun x => (same x).mpr),
    fun h a b ab ba => h a b (fun x => ⟨ab x, ba x⟩)⟩

/-- The inserted set variable is fresh: the comprehension body sees only
its element and the original parameter assignment. -/
theorem eval_comprehension (p : Formula) (s : Nat → V) :
    eval E (comprehensionFormula p) s ↔
      ∃ a, ∀ x, E x a ↔ eval E p (pushValue s x) := by
  have assignment (a x : V) :
      pushValue (pushValue s a) x ∘ lift Nat.succ = pushValue s x := by
    funext i
    cases i <;> rfl
  simp only [comprehensionFormula, sourceIff, eval, eval_rename, assignment,
    pushValue, iff_def]

theorem valid_comprehensionSchema_iff (n : Nat) (p : Formula) :
    (∀ s : Nat → V, eval E (comprehensionSchema n p) s) ↔
      ∀ s : Nat → V, ∃ a, ∀ x, E x a ↔ eval E p (pushValue s x) := by
  constructor
  · intro h s
    exact (eval_comprehension p s).mp (allPrefix_elim n h s)
  · intro h s
    exact eval_allPrefix (fun s => (eval_comprehension p s).mpr (h s)) n s

theorem SetModel.assignmentValid (model : SetModel E) : Theory.AssignmentValid Axiom E := by
  intro p hAxiom s
  rcases hAxiom with equality | setAxiom
  · rcases equality with rfl | rfl | rfl | rfl
    · exact eval_fixedRefl E s
    · exact eval_fixedSym E s
    · exact eval_fixedTrans E s
    · exact eval_fixedEqElem E s
  · rcases setAxiom with rfl | ⟨n, body, _, stratified, rfl⟩
    · exact (eval_extensionality s).mpr model.extensional
    · exact (valid_comprehensionSchema_iff n body).mpr
        (model.comprehension body stratified) s

theorem SetModel.of_assignmentValid (inhabited : Nonempty V)
    (valid : Theory.AssignmentValid Axiom E) : SetModel E := by
  obtain ⟨point⟩ := inhabited
  refine ⟨⟨point⟩, ?_, ?_⟩
  · exact (eval_extensionality (fun _ => point)).mp
      (valid fixedExt (.inr (.inl rfl)) (fun _ => point))
  · intro p stratified s
    obtain ⟨n, bounded⟩ := formula_bounded p
    have inScope : Bound p (n + 1) := bounded.mono (by omega)
    exact (valid_comprehensionSchema_iff n p).mp
      (valid _ (.inr (.inr ⟨n, p, inScope, stratified, rfl⟩))) s

/-- The semantic model interface is exactly the displayed first-order theory. -/
theorem setModel_iff_assignmentValid : SetModel E ↔
    Nonempty V ∧ Theory.AssignmentValid Axiom E :=
  ⟨fun model => ⟨model.nonempty, model.assignmentValid⟩,
    fun h => SetModel.of_assignmentValid h.1 h.2⟩

theorem SetModel.consistent (model : SetModel E) : Consistent :=
  Theory.consistent_of_model E Axiom model.nonempty model.assignmentValid

namespace SetModel
variable (model : SetModel E)
include model

theorem universal_exists : ∃ a, ∀ x, E x a := by
  obtain ⟨point⟩ := model.nonempty
  obtain ⟨a, ha⟩ := model.comprehension (.eq 0 0) ⟨fun _ => 0, rfl⟩ (fun _ => point)
  exact ⟨a, fun x => (ha x).mpr rfl⟩

theorem empty_exists : ∃ a, Empty E a := by
  obtain ⟨point⟩ := model.nonempty
  obtain ⟨a, ha⟩ := model.comprehension .bot ⟨fun _ => 0, trivial⟩ (fun _ => point)
  exact ⟨a, fun x hx => (ha x).mp hx⟩

theorem pair_exists (a b : V) : ∃ p, Pair E a b p := by
  obtain ⟨p, hp⟩ := model.comprehension (.or (.eq 0 1) (.eq 0 2))
    ⟨fun _ => 0, rfl, rfl⟩ (pushValue (fun _ => b) a)
  exact ⟨p, hp⟩

theorem orderedPair_exists (a b : V) : ∃ p, OrderedPair E a b p :=
  OpenTuring.Logic.FirstOrder.Internal.orderedPair_exists model.pair_exists a b

end SetModel

end OpenTuring.Theory.NF
