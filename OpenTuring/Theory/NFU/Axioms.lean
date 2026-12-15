module
public import OpenTuring.Theory.NFU.Syntax

/-! The closed first-order set axioms of NFU. Logical equality is supplied
by the chosen proof backend. Comprehension returns a set, extensionality is
restricted to sets, and the set predicate has no type restriction. Infinity
and Cantorian sets are not part of this core axiom predicate. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.Logic.Membership (pushValue lift)

def Formula.iff (p q : Formula) : Formula := .and (.imp p q) (.imp q p)

def memberSetFormula : Formula := .all (.all (.imp (.mem 0 1) (.set 1)))

def extensionalityFormula : Formula :=
  .all (.all (.imp (.and (.set 1) (.set 0))
    (.imp (.all (Formula.iff (.mem 0 2) (.mem 0 1))) (.eq 1 0))))

def comprehensionFormula (body : Formula) : Formula :=
  .ex (.and (.set 0) (.all (Formula.iff (.mem 0 1) (body.rename (lift Nat.succ)))))

def comprehensionSchema (n : Nat) (body : Formula) : Formula :=
  (comprehensionFormula body).allPrefix n

theorem comprehension_closed {n : Nat} {p : Formula} (scope : p.Bound (n+1)) :
    (comprehensionSchema n p).Closed := by
  apply Formula.allPrefix_bound (m := 0)
  have shifted := p.rename_bound scope (lift Nat.succ) (m := n+2) (by
    intro i inside
    cases i <;> simp only [lift] <;> omega)
  simpa (disch := omega) [comprehensionFormula,Formula.iff,Formula.Bound,Nat.add_assoc] using shifted

def Axiom (p : Formula) : Prop :=
  p = memberSetFormula ∨ p = extensionalityFormula ∨
    ∃n body, body.Bound (n+1) ∧ Stratified body ∧ p = comprehensionSchema n body

theorem axiom_closed {p : Formula} (member : Axiom p) : p.Closed := by
  rcases member with rfl | rfl | ⟨n,body,scope,_,rfl⟩
  · simp [memberSetFormula,Formula.Closed,Formula.Bound]
  · simp [extensionalityFormula,Formula.iff,Formula.Closed,Formula.Bound]
  · exact comprehension_closed scope

variable {V : Type u} {S : V → Prop} {E : V → V → Prop}

theorem eval_memberSet (env : Nat → V) :
    memberSetFormula.eval S E env ↔ ∀{x a}, E x a → S a := by
  change (∀a x, E x a → S a) ↔ _
  exact ⟨fun h _ _ => h _ _,fun h _ _ => h⟩

theorem eval_extensionality (env : Nat → V) :
    extensionalityFormula.eval S E env ↔
      ∀{a b}, S a → S b → (∀x, E x a ↔ E x b) → a = b := by
  change (∀a b, S a ∧ S b → (∀x, (E x a → E x b) ∧ (E x b → E x a)) → a = b) ↔ _
  constructor
  · intro h a b sa sb same
    exact h a b ⟨sa,sb⟩ (fun x => ⟨(same x).mp,(same x).mpr⟩)
  · intro h a b sets same
    exact h sets.1 sets.2 (fun x => ⟨(same x).1,(same x).2⟩)

theorem eval_comprehension (p : Formula) (env : Nat → V) :
    (comprehensionFormula p).eval S E env ↔
      ∃a, S a ∧ ∀x, E x a ↔ p.eval S E (pushValue env x) := by
  have assignment (a x : V) :
      pushValue (pushValue env a) x ∘ lift Nat.succ = pushValue env x := by
    funext i
    cases i <;> rfl
  simp only [comprehensionFormula,Formula.iff,Formula.eval,Formula.eval_rename,assignment,
    pushValue,iff_def]

theorem valid_comprehensionSchema_iff (n : Nat) (p : Formula) :
    (∀env : Nat → V, (comprehensionSchema n p).eval S E env) ↔
      ∀env : Nat → V, ∃a, S a ∧ ∀x, E x a ↔ p.eval S E (pushValue env x) := by
  constructor
  · intro h env
    exact (eval_comprehension p env).mp (Formula.allPrefix_elim n h env)
  · intro h env
    exact Formula.eval_allPrefix (fun env => (eval_comprehension p env).mpr (h env)) n env

theorem SetModel.valid_axioms (model : SetModel S E) :
    ∀p, Axiom p → ∀env : Nat → V, p.eval S E env := by
  intro p member env
  rcases member with rfl | rfl | ⟨n,body,_,stratified,rfl⟩
  · exact (eval_memberSet env).mpr model.member_set
  · exact (eval_extensionality env).mpr model.extensional
  · exact (valid_comprehensionSchema_iff n body).mpr (model.comprehension body stratified) env

theorem SetModel.of_valid_axioms [Nonempty V]
    (valid : ∀p, Axiom p → ∀env : Nat → V, p.eval S E env) : SetModel S E := by
  obtain ⟨point⟩ := ‹Nonempty V›
  refine ⟨?_,?_,?_⟩
  · exact (eval_memberSet (fun _ => point)).mp (valid _ (.inl rfl) _)
  · exact (eval_extensionality (fun _ => point)).mp (valid _ (.inr (.inl rfl)) _)
  · intro p stratified env
    obtain ⟨n,scope⟩ := p.bounded
    have enlarged := scope.mono (Nat.le_succ n)
    exact (valid_comprehensionSchema_iff n p).mp
      (valid _ (.inr (.inr ⟨n,p,enlarged,stratified,rfl⟩))) env

theorem setModel_iff_valid_axioms [Nonempty V] :
    SetModel S E ↔ ∀p, Axiom p → ∀env : Nat → V, p.eval S E env :=
  ⟨SetModel.valid_axioms,SetModel.of_valid_axioms⟩

/-- Exact model contract without a hidden `[Nonempty V]` parameter. -/
theorem inhabitedSetModel_iff_valid_axioms :
    InhabitedSetModel S E ↔ Nonempty V ∧ ∀p, Axiom p → ∀env : Nat → V, p.eval S E env := by
  constructor
  · intro model
    exact ⟨model.nonempty, model.toSetModel.valid_axioms⟩
  · rintro ⟨inhabited, valid⟩
    letI := inhabited
    exact (SetModel.of_valid_axioms valid).withNonempty inhabited

end OpenTuring.Theory.NFU
