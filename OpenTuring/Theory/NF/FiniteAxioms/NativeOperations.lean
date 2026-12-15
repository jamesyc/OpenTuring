module
public import OpenTuring.Theory.NF.FiniteAxioms.CoreOperations
public import OpenTuring.Theory.NF.FiniteAxioms.TermCompilation

/-! The generated relation expressions commute with the native equality
quotient. Partial lift and converse outputs are restricted to their stated
pair shapes before they are compared. This is a consequence of the displayed
core clauses, not an extra congruence assumption. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.NativeTerms
open FiniteBasis.Reified
variable {A : Type u} {s : Signature A} (laws : CoreLaws s) {n : Nat} (env : Fin n → A)

def qeval (term : Term n) : laws.Space := laws.inj (TermCompilation.rawEval s env term)

@[simp] theorem qeval_variable (i : Fin n) : qeval laws env (.bvar i) = laws.inj (env i) := rfl
@[simp] theorem qeval_singleton (a : Term n) :
    qeval laws env (singleton a) = laws.finiteBasis.singleton (qeval laws env a) := rfl
@[simp] theorem qeval_unordered (a b : Term n) :
    qeval laws env (unordered a b) = laws.finiteBasis.unordered (qeval laws env a) (qeval laws env b) := rfl
@[simp] theorem qeval_pair (a b : Term n) :
    qeval laws env (pair a b) = laws.finiteBasis.pair (qeval laws env a) (qeval laws env b) := rfl
@[simp] theorem qeval_inter (a b : Term n) :
    qeval laws env (inter a b) = laws.finiteBasis.inter (qeval laws env a) (qeval laws env b) :=
  laws.inj_inter _ _
@[simp] theorem qeval_compl (a : Term n) :
    qeval laws env (compl a) = laws.finiteBasis.compl (qeval laws env a) := laws.inj_compl _
@[simp] theorem qeval_rightCylinder (a : Term n) :
    qeval laws env (rightCylinder a) = laws.finiteBasis.rightCylinder (qeval laws env a) :=
  laws.inj_rightCylinder _
@[simp] theorem qeval_allSlice (a : Term n) :
    qeval laws env (allSlice a) = laws.finiteBasis.allSlice (qeval laws env a) := laws.inj_allSlice _
@[simp] theorem qeval_singletonClass : qeval laws env singletonClass = laws.finiteBasis.singletonClass := rfl
@[simp] theorem qeval_subsetRelation : qeval laws env subsetRelation = laws.finiteBasis.subsetRelation := rfl

@[simp] theorem qeval_empty : qeval laws env empty = laws.finiteBasis.empty := by
  simp only [empty,FiniteBasis.empty,qeval_inter,qeval_compl,qeval_singletonClass]

@[simp] theorem qeval_universal : qeval laws env universal = laws.finiteBasis.universal := by
  simp only [universal,FiniteBasis.universal,qeval_compl,qeval_empty]

@[simp] theorem qeval_difference (a b : Term n) :
    qeval laws env (difference a b) = laws.finiteBasis.difference (qeval laws env a) (qeval laws env b) := by
  simp only [difference,FiniteBasis.difference,qeval_inter,qeval_compl]

@[simp] theorem qeval_pairs : qeval laws env pairs = laws.finiteBasis.pairs := by
  simp only [pairs,FiniteBasis.pairs,qeval_rightCylinder,qeval_universal]

@[simp] theorem qeval_reverse (r : Term n) :
    qeval laws env (reverse r) = laws.finiteBasis.reverse (qeval laws env r) := by
  rw [reverse,FiniteBasis.reverse,qeval_inter,qeval_pairs]
  apply laws.inter_eq_of_guard
  intro p within
  obtain ⟨a,b,rfl⟩ := (laws.finiteBasis.mem_pairs p).mp within
  exact (laws.raw_converse (TermCompilation.rawEval s env r) a b).trans
    (laws.finiteBasis.mem_converse _ a b).symm

@[simp] theorem qeval_product (a b : Term n) :
    qeval laws env (product a b) = laws.finiteBasis.product (qeval laws env a) (qeval laws env b) := by
  simp only [product,FiniteBasis.product,qeval_inter,qeval_reverse,qeval_rightCylinder]

@[simp] theorem qeval_relationLift (r : Term n) :
    qeval laws env (relationLift r) = laws.finiteBasis.relationLift (qeval laws env r) := by
  rw [relationLift,FiniteBasis.relationLift,qeval_inter,qeval_product,qeval_singletonClass]
  apply laws.inter_eq_of_guard
  intro p within
  obtain ⟨a,b,rfl,ha,hb⟩ := (laws.finiteBasis.mem_product _ _ p).mp within
  obtain ⟨a,rfl⟩ := (laws.finiteBasis.mem_singletonClass a).mp ha
  obtain ⟨b,rfl⟩ := (laws.finiteBasis.mem_singletonClass b).mp hb
  exact (laws.raw_liftPair (TermCompilation.rawEval s env r) a b).trans
    (laws.finiteBasis.mem_liftPair _ a b).symm

@[simp] theorem qeval_range (r : Term n) :
    qeval laws env (range r) = laws.finiteBasis.range (qeval laws env r) := by
  simp only [range,FiniteBasis.range,qeval_compl,qeval_allSlice,qeval_relationLift]

@[simp] theorem qeval_domain (r : Term n) :
    qeval laws env (domain r) = laws.finiteBasis.domain (qeval laws env r) := by
  simp only [domain,FiniteBasis.domain,qeval_range,qeval_reverse]

@[simp] theorem qeval_singletons (x : Term n) :
    qeval laws env (singletons x) = laws.finiteBasis.singletons (qeval laws env x) := by
  simp only [singletons,FiniteBasis.singletons,qeval_range,qeval_relationLift,qeval_rightCylinder]

@[simp] theorem qeval_desingletons (x : Term n) :
    qeval laws env (desingletons x) = laws.finiteBasis.desingletons (qeval laws env x) := by
  simp only [desingletons,FiniteBasis.desingletons,qeval_allSlice,qeval_rightCylinder]

@[simp] theorem qeval_identity : qeval laws env identity = laws.finiteBasis.identity := by
  simp only [identity,FiniteBasis.identity,qeval_inter,qeval_subsetRelation,qeval_pairs,qeval_reverse]

@[simp] theorem qeval_membershipRelation :
    qeval laws env membershipRelation = laws.finiteBasis.membershipRelation := by
  simp only [membershipRelation,FiniteBasis.membershipRelation,qeval_inter,qeval_subsetRelation,
    qeval_product,qeval_singletonClass,qeval_universal]

@[simp] theorem qeval_triples : qeval laws env triples = laws.finiteBasis.triples := by
  simp only [triples,FiniteBasis.triples,qeval_product,qeval_singletons,qeval_singletonClass,qeval_pairs]

@[simp] theorem qeval_secondLift (r : Term n) :
    qeval laws env (secondLift r) = laws.finiteBasis.secondLift (qeval laws env r) := by
  rw [secondLift,FiniteBasis.secondLift,qeval_inter,qeval_triples]
  apply laws.inter_eq_of_guard
  intro p within
  obtain ⟨a,b,c,rfl⟩ := (laws.finiteBasis.mem_triples p).mp within
  exact (laws.raw_liftSecond (TermCompilation.rawEval s env r) a b c).trans
    (laws.finiteBasis.mem_liftSecond _ a b c).symm

@[simp] theorem qeval_firstLift (r : Term n) :
    qeval laws env (firstLift r) = laws.finiteBasis.firstLift (qeval laws env r) := by
  rw [firstLift,FiniteBasis.firstLift,qeval_inter,qeval_triples]
  apply laws.inter_eq_of_guard
  intro p within
  obtain ⟨a,b,c,rfl⟩ := (laws.finiteBasis.mem_triples p).mp within
  exact (laws.raw_liftFirst (TermCompilation.rawEval s env r) a b c).trans
    (laws.finiteBasis.mem_liftFirst _ a b c).symm

@[simp] theorem qeval_compose (r t : Term n) :
    qeval laws env (compose r t) = laws.finiteBasis.compose (qeval laws env r) (qeval laws env t) := by
  simp only [compose,FiniteBasis.compose,qeval_range,qeval_inter,qeval_firstLift,qeval_reverse,qeval_secondLift]

@[simp] theorem qeval_union (a b : Term n) :
    qeval laws env (union a b) = laws.finiteBasis.union (qeval laws env a) (qeval laws env b) := by
  simp only [union,FiniteBasis.union,qeval_compl,qeval_inter]

end OpenTuring.Theory.NF.FiniteAxioms.NativeTerms
