module
public import OpenTuring.Theory.NF.FiniteBasis.TermOperations
public import OpenTuring.Logic.Membership.ScopedFormula

/-! Executable, scoped term witnesses for NF comprehension. The compiler
uses a finite stratification certificate, reverses its types, and emits the
explicit assignment-relation expression. Correctness reuses the established
finite-basis interpretation, rather than assuming a comprehension instance.
This is a term compiler; an arithmetic proof-code compiler is a further layer. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteBasis.Reified

def raise {n : Nat} : Nat → Term n → Term n
  | 0,x => x
  | count+1,x => singleton (raise count x)

def singletonIterate {n : Nat} : Nat → Term n → Term n
  | 0,x => x
  | count+1,x => singletons (singletonIterate count x)

def desingletonIterate {n : Nat} : Nat → Term n → Term n
  | 0,x => x
  | count+1,x => desingletons (desingletonIterate count x)

def relationIterate {n : Nat} : Nat → Term n → Term n
  | 0,r => r
  | count+1,r => relationLift (relationIterate count r)

def assignmentCode {n : Nat} : List Nat → (Nat → Term n) → Term n
  | [],_ => universal
  | type::types,params => pair (raise (type+2*types.length) (params 0))
      (assignmentCode types (fun i => params (i+1)))

def assignments {n : Nat} : List Nat → Term n
  | [] => singleton universal
  | type::types => product (singletonIterate (type+2*types.length) universal) (assignments types)

def projection {n : Nat} : List Nat → Nat → Term n
  | [],_ => empty
  | type::types,0 => inter (firstLift identity) (rightCylinder (assignments (type::types)))
  | type::types,i+1 => inter (secondLift (projection types i)) (rightCylinder (assignments (type::types)))

def equalitySet {n : Nat} (types : List Nat) (i j : Nat) : Term n :=
  range (inter (projection types i) (projection types j))

def membershipSet {n : Nat} (types : List Nat) (i j : Nat) : Term n :=
  range (inter
    (compose (reverse (relationIterate (types.getD j 0+2*types.length) membershipRelation))
      (projection types i)) (projection types j))

def compile {n : Nat} (types : List Nat) : TypeAnnotatedFormula → Term n
  | .bot => empty
  | .eq i j => equalitySet types i j
  | .mem i j => membershipSet types i j
  | .and p q => inter (compile types p) (compile types q)
  | .or p q => union (compile types p) (compile types q)
  | .imp p q => union (difference (assignments types) (compile types p)) (compile types q)
  | .all type body => difference (assignments types)
      (range (difference (assignments (type.toNat::types)) (compile (type.toNat::types) body)))
  | .ex type body => range (compile (type.toNat::types) body)

def comprehensionSet {n : Nat} (type : Nat) (types : List Nat) (p : TypeAnnotatedFormula)
    (params : Nat → Term n) : Term n :=
  desingletonIterate (type+2*types.length)
    (domain (inter (compile (type::types) p)
      (rightCylinder (singleton (assignmentCode types params)))))

/-- Only the declared binder slots can occur in the output term. Indices
beyond the parameter list use a fixed closed term and are semantically unused. -/
def parameter (n i : Nat) : Term n := if h : i < n then .bvar ⟨i,h⟩ else universal

/-- The explicit witness for the comprehension variable of type `type`, with
the remaining type labels specifying its finite list of parameters. -/
def witness (type : Int) (types : List Int) (p : TypeAnnotatedFormula) : Term types.length :=
  let ceiling := max p.maximum (TypeAnnotatedFormula.labelsMaximum (type::types))
  comprehensionSet (ceiling-type).toNat (TypeAnnotatedFormula.reverseLabels ceiling types)
    (p.reverse ceiling) (parameter types.length)

variable {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E) {n : Nat}
  (env : Fin n → V)

@[simp] theorem eval_raise (count : Nat) (x : Term n) :
    eval basis env (raise count x) = basis.raise count (eval basis env x) := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [raise,FiniteBasis.raise,eval_singleton,ih]

@[simp] theorem eval_singletonIterate (count : Nat) (x : Term n) :
    eval basis env (singletonIterate count x) = basis.singletonIterate count (eval basis env x) := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [singletonIterate,FiniteBasis.singletonIterate,eval_singletons,ih]

@[simp] theorem eval_desingletonIterate (count : Nat) (x : Term n) :
    eval basis env (desingletonIterate count x) = basis.desingletonIterate count (eval basis env x) := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [desingletonIterate,FiniteBasis.desingletonIterate,eval_desingletons,ih]

@[simp] theorem eval_relationIterate (count : Nat) (r : Term n) :
    eval basis env (relationIterate count r) = basis.relationIterate count (eval basis env r) := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [relationIterate,FiniteBasis.relationIterate,eval_relationLift,ih]

@[simp] theorem eval_assignmentCode (types : List Nat) (params : Nat → Term n) :
    eval basis env (assignmentCode types params) =
      basis.assignmentCode types (fun i => eval basis env (params i)) := by
  induction types generalizing params with
  | nil => rfl
  | cons type types ih =>
    simp only [assignmentCode,FiniteBasis.assignmentCode,eval_pair,eval_raise,ih]

@[simp] theorem eval_assignments (types : List Nat) :
    eval basis env (assignments types) = basis.assignments types := by
  induction types with
  | nil => rfl
  | cons type types ih =>
    simp only [assignments,FiniteBasis.assignments,eval_product,eval_singletonIterate,eval_universal,ih]

@[simp] theorem eval_projection (types : List Nat) (i : Nat) :
    eval basis env (projection types i) = basis.projection types i := by
  induction types generalizing i with
  | nil => rfl
  | cons type types ih =>
    cases i <;> simp only [projection,FiniteBasis.projection,eval_inter,eval_firstLift,eval_secondLift,
      eval_identity,eval_rightCylinder,eval_assignments,ih]

@[simp] theorem eval_equalitySet (types : List Nat) (i j : Nat) :
    eval basis env (equalitySet types i j) = basis.equalitySet types i j := by
  simp only [equalitySet,FiniteBasis.equalitySet,eval_range,eval_inter,eval_projection]

@[simp] theorem eval_membershipSet (types : List Nat) (i j : Nat) :
    eval basis env (membershipSet types i j) = basis.membershipSet types i j := by
  simp only [membershipSet,FiniteBasis.membershipSet,eval_range,eval_inter,eval_compose,eval_reverse,
    eval_relationIterate,eval_membershipRelation,eval_projection]

@[simp] theorem eval_compile (types : List Nat) (p : TypeAnnotatedFormula) :
    eval basis env (compile types p) = basis.compile types p := by
  induction p generalizing types <;>
    simp only [compile,FiniteBasis.compile,eval_empty,eval_equalitySet,eval_membershipSet,
      eval_inter,eval_union,eval_difference,eval_assignments,eval_range, *]

@[simp] theorem eval_comprehensionSet (type : Nat) (types : List Nat) (p : TypeAnnotatedFormula)
    (params : Nat → Term n) :
    eval basis env (comprehensionSet type types p params) =
      basis.comprehensionSet type types p (fun i => eval basis env (params i)) := by
  simp only [comprehensionSet,FiniteBasis.comprehensionSet,eval_desingletonIterate,eval_domain,
    eval_inter,eval_compile,eval_rightCylinder,eval_singleton,eval_assignmentCode]

@[simp] theorem eval_parameter (i : Nat) :
    eval basis env (parameter n i) = if h : i < n then env ⟨i,h⟩ else basis.universal := by
  by_cases bound : i < n <;> simp [parameter,bound]

theorem witness_spec (type : Int) (types : List Int) (p : TypeAnnotatedFormula)
    (checked : p.check (type::types) = true) (env : Fin types.length → V) (x : V) :
    E x (eval basis env (witness type types p)) ↔
      OpenTuring.Logic.Membership.eval E p.formula
        (OpenTuring.Logic.Membership.pushValue
          (fun i => if h : i < types.length then env ⟨i,h⟩ else basis.universal) x) := by
  let ceiling := max p.maximum (TypeAnnotatedFormula.labelsMaximum (type::types))
  have valid := p.reverse_valid_auto (type::types) checked
  have result := basis.comprehensionSet_spec (ceiling-type).toNat
    (TypeAnnotatedFormula.reverseLabels ceiling types) (p.reverse ceiling) valid
      (fun i => if h : i < types.length then env ⟨i,h⟩ else basis.universal) x
  simpa only [witness,eval_comprehensionSet,eval_parameter,TypeAnnotatedFormula.formula_reverse]
    using result

/-- Correctness with exactly the declared parameter slots, without any
extraneous total assignment or unspecified free variables. -/
theorem witness_scoped_spec (type : Int) (types : List Int) (p : TypeAnnotatedFormula)
    (checked : p.check (type::types) = true) (env : Fin types.length → V) (x : V) :
    E x (eval basis env (witness type types p)) ↔
      p.formula.evalScoped E (by simpa using (p.sound (type::types) checked).1) (Fin.cases x env) := by
  rw [witness_spec basis type types p checked env x]
  symm
  apply OpenTuring.Logic.Membership.Formula.evalScoped_iff_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [OpenTuring.Logic.Membership.pushValue,Fin.cases_succ,Fin.val_succ,dite_eq_left j.isLt]

end OpenTuring.Theory.NF.FiniteBasis.Reified
