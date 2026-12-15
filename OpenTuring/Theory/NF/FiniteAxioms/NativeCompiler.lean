module
public import OpenTuring.Theory.NF.FiniteAxioms.NativeOperations
public import OpenTuring.Theory.NF.FiniteAxioms.CoreTranslation

/-! Correctness of the explicit comprehension term in every native model of
the twenty-two core clauses. All terms are evaluated before quotienting.
The proof uses the checked guards on partial operations and introduces no
representative-selection operation into the generated syntax. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.NativeTerms
open FFL FFL.FirstOrder
open FiniteBasis.Reified
variable {A : Type u} {s : Signature A} (laws : CoreLaws s) {n : Nat} (env : Fin n → A)

@[simp] theorem qeval_raise (count : Nat) (x : Term n) :
    qeval laws env (raise count x) = laws.finiteBasis.raise count (qeval laws env x) := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [raise,FiniteBasis.raise,qeval_singleton,ih]

@[simp] theorem qeval_singletonIterate (count : Nat) (x : Term n) :
    qeval laws env (singletonIterate count x) = laws.finiteBasis.singletonIterate count (qeval laws env x) := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [singletonIterate,FiniteBasis.singletonIterate,qeval_singletons,ih]

@[simp] theorem qeval_desingletonIterate (count : Nat) (x : Term n) :
    qeval laws env (desingletonIterate count x) = laws.finiteBasis.desingletonIterate count (qeval laws env x) := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [desingletonIterate,FiniteBasis.desingletonIterate,qeval_desingletons,ih]

@[simp] theorem qeval_relationIterate (count : Nat) (r : Term n) :
    qeval laws env (relationIterate count r) = laws.finiteBasis.relationIterate count (qeval laws env r) := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [relationIterate,FiniteBasis.relationIterate,qeval_relationLift,ih]

@[simp] theorem qeval_assignmentCode (types : List Nat) (params : Nat → Term n) :
    qeval laws env (assignmentCode types params) =
      laws.finiteBasis.assignmentCode types (fun i => qeval laws env (params i)) := by
  induction types generalizing params with
  | nil => exact qeval_universal laws env
  | cons type types ih =>
    simp only [assignmentCode,FiniteBasis.assignmentCode,qeval_pair,qeval_raise,ih]

@[simp] theorem qeval_assignments (types : List Nat) :
    qeval laws env (assignments types) = laws.finiteBasis.assignments types := by
  induction types with
  | nil => simp only [assignments,FiniteBasis.assignments,qeval_singleton,qeval_universal]
  | cons type types ih =>
    simp only [assignments,FiniteBasis.assignments,qeval_product,qeval_singletonIterate,qeval_universal,ih]

@[simp] theorem qeval_projection (types : List Nat) (i : Nat) :
    qeval laws env (projection types i) = laws.finiteBasis.projection types i := by
  induction types generalizing i with
  | nil => exact qeval_empty laws env
  | cons type types ih =>
    cases i <;> simp only [projection,FiniteBasis.projection,qeval_inter,qeval_firstLift,qeval_secondLift,
      qeval_identity,qeval_rightCylinder,qeval_assignments,ih]

@[simp] theorem qeval_equalitySet (types : List Nat) (i j : Nat) :
    qeval laws env (equalitySet types i j) = laws.finiteBasis.equalitySet types i j := by
  simp only [equalitySet,FiniteBasis.equalitySet,qeval_range,qeval_inter,qeval_projection]

@[simp] theorem qeval_membershipSet (types : List Nat) (i j : Nat) :
    qeval laws env (membershipSet types i j) = laws.finiteBasis.membershipSet types i j := by
  simp only [membershipSet,FiniteBasis.membershipSet,qeval_range,qeval_inter,qeval_compose,qeval_reverse,
    qeval_relationIterate,qeval_membershipRelation,qeval_projection]

@[simp] theorem qeval_compile (types : List Nat) (p : TypeAnnotatedFormula) :
    qeval laws env (compile types p) = laws.finiteBasis.compile types p := by
  induction p generalizing types <;>
    simp only [compile,FiniteBasis.compile,qeval_empty,qeval_equalitySet,qeval_membershipSet,
      qeval_inter,qeval_union,qeval_difference,qeval_assignments,qeval_range, *]

@[simp] theorem qeval_comprehensionSet (type : Nat) (types : List Nat) (p : TypeAnnotatedFormula)
    (params : Nat → Term n) :
    qeval laws env (comprehensionSet type types p params) =
      laws.finiteBasis.comprehensionSet type types p (fun i => qeval laws env (params i)) := by
  simp only [comprehensionSet,FiniteBasis.comprehensionSet,qeval_desingletonIterate,qeval_domain,
    qeval_inter,qeval_compile,qeval_rightCylinder,qeval_singleton,qeval_assignmentCode]

@[simp] theorem qeval_parameter (i : Nat) :
    qeval laws env (parameter n i) = if h : i < n then laws.inj (env ⟨i,h⟩) else laws.finiteBasis.universal := by
  by_cases bound : i < n <;> simp [parameter,bound]

theorem qeval_witness (type : Int) (types : List Int) (p : TypeAnnotatedFormula)
    (env : Fin types.length → A) :
    qeval laws env (FiniteBasis.Reified.witness type types p) =
      FiniteBasis.Reified.eval laws.finiteBasis (fun i => laws.inj (env i))
        (FiniteBasis.Reified.witness type types p) := by
  simp only [FiniteBasis.Reified.witness,qeval_comprehensionSet,eval_comprehensionSet,
    qeval_parameter,eval_parameter]

include laws in
/-- Native term evaluation, followed by the core equality quotient, agrees
with the exact first-order reading of the certified comprehension formula. -/
theorem witness_spec (type : Int) (types : List Int) (p : TypeAnnotatedFormula)
    (checked : p.check (type::types) = true) (env : Fin types.length → A) (x : A) :
    s.member x ((TermCompilation.witness type types p).val (s := structureOf s) env Empty.elim) ↔
      @Semiformula.Evalb language A (types.length+1) (structureOf s) (Fin.cases x env)
        (OpenTuring.Logic.Membership.PredicateEmbedding.embed RelationSymbol.equal RelationSymbol.member
          p.formula (by simpa using (p.sound (type::types) checked).1)) := by
  have meaning := FiniteBasis.Reified.witness_scoped_spec laws.finiteBasis type types p checked
    (fun i => laws.inj (env i)) (laws.inj x)
  have reading := laws.quotientReading.eval_embed p.formula
    (show OpenTuring.Logic.Membership.Bound p.formula (types.length+1) from by
      simpa using (p.sound (type::types) checked).1) (Fin.cases x env)
  have same : (fun i : Fin (types.length+1) =>
      laws.quotientReading.map ((Fin.cases x env : Fin (types.length+1) → A) i)) =
      Fin.cases (laws.inj x) (fun i => laws.inj (env i)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [same] at reading
  calc
    s.member x ((TermCompilation.witness type types p).val (s := structureOf s) env Empty.elim) ↔
        laws.membership (laws.inj x) (qeval laws env (FiniteBasis.Reified.witness type types p)) := by
      rw [TermCompilation.witness,TermCompilation.lower_raw_eval]
      rfl
    _ ↔ _ := by rw [qeval_witness]; exact meaning.trans reading.symm

end OpenTuring.Theory.NF.FiniteAxioms.NativeTerms
