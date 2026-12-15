module
public import OpenTuring.Theory.NF.FiniteBasis.Assignments
public import OpenTuring.Theory.NF.ReverseStratification
public import OpenTuring.Logic.SetSemantics

/-! A structural compiler for every reverse-stratified membership formula.
The generated set is a finite expression in the thirteen elementary
operations. No instance of comprehension is used to construct it. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteBasis
open OpenTuring.Logic.Membership
variable {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E)

def union (a b : V) : V := basis.compl (basis.inter (basis.compl a) (basis.compl b))

theorem mem_union (a b x : V) : E x (basis.union a b) ↔ E x a ∨ E x b := by
  classical
  simp only [union,basis.mem_compl,basis.mem_inter]
  constructor
  · intro denied
    by_cases first : E x a
    · exact .inl first
    · exact .inr (Classical.byContradiction (fun second => denied ⟨first,second⟩))
  · rintro (first | second) ⟨noFirst,noSecond⟩
    · exact noFirst first
    · exact noSecond second

def relationIterate : Nat → V → V
  | 0,r => r
  | n+1,r => basis.relationLift (relationIterate n r)

theorem pair_mem_membershipRelation (a b : V) :
    E (basis.pair (basis.singleton a) b) basis.membershipRelation ↔ E a b := by
  rw [basis.mem_membershipRelation]
  constructor
  · rintro ⟨c,d,shape,member⟩
    obtain ⟨single,same⟩ := basis.pair_injective shape
    have same' := basis.singleton_injective single
    subst c
    subst d
    exact member
  · intro h
    exact ⟨a,b,rfl,h⟩

theorem pair_mem_membershipIterate (n : Nat) (a b : V) :
    E (basis.pair (basis.raise (n+1) a) (basis.raise n b))
      (basis.relationIterate n basis.membershipRelation) ↔ E a b := by
  induction n with
  | zero => exact basis.pair_mem_membershipRelation a b
  | succ n ih =>
    change E (basis.pair (basis.singleton (basis.raise (n+1) a)) (basis.singleton (basis.raise n b)))
      (basis.relationLift (basis.relationIterate n basis.membershipRelation)) ↔ _
    exact (basis.pair_mem_relationLift _ _ _).trans ih

def Represents (types : List Nat) (p : Formula) (a : V) : Prop :=
  ∀ code, E code a ↔ ∃ env : Nat → V, code = basis.assignmentCode types env ∧ eval E p env

namespace Represents
variable {basis} {types : List Nat} {p q : Formula} {a b : V}

theorem at_assignment (represented : basis.Represents types p a) (scope : Bound p types.length)
    (env : Nat → V) : E (basis.assignmentCode types env) a ↔ eval E p env := by
  constructor
  · intro member
    obtain ⟨other,same,truth⟩ := (represented _).mp member
    exact (eval_congr_bound p scope (basis.assignmentCode_injective types same)).mpr truth
  · intro truth
    exact (represented _).mpr ⟨env,rfl,truth⟩

theorem congr (represented : basis.Represents types p a)
    (same : ∀ env, eval E p env ↔ eval E q env) : basis.Represents types q a := by
  intro code
  exact (represented code).trans (exists_congr (fun env => and_congr Iff.rfl (same env)))

theorem neg (represented : basis.Represents types p a) (scope : Bound p types.length) :
    basis.Represents types (.imp p .bot) (basis.difference (basis.assignments types) a) := by
  intro code
  rw [basis.mem_difference,basis.mem_assignments]
  constructor
  · rintro ⟨⟨env,rfl⟩,missing⟩
    exact ⟨env,rfl,fun h => missing ((represented.at_assignment scope env).mpr h)⟩
  · rintro ⟨env,rfl,missing⟩
    exact ⟨⟨env,rfl⟩,fun h => missing ((represented.at_assignment scope env).mp h)⟩

theorem and (first : basis.Represents types p a) (second : basis.Represents types q b)
    (scope : Bound q types.length) : basis.Represents types (.and p q) (basis.inter a b) := by
  intro code
  rw [basis.mem_inter]
  constructor
  · rintro ⟨left,right⟩
    obtain ⟨env,rfl,truth⟩ := (first _).mp left
    exact ⟨env,rfl,truth,(second.at_assignment scope env).mp right⟩
  · rintro ⟨env,rfl,left,right⟩
    exact ⟨(first _).mpr ⟨env,rfl,left⟩,(second _).mpr ⟨env,rfl,right⟩⟩

theorem or (first : basis.Represents types p a) (second : basis.Represents types q b) :
    basis.Represents types (.or p q) (basis.union a b) := by
  intro code
  rw [basis.mem_union]
  constructor
  · rintro (left | right)
    · obtain ⟨env,shape,truth⟩ := (first _).mp left
      exact ⟨env,shape,.inl truth⟩
    · obtain ⟨env,shape,truth⟩ := (second _).mp right
      exact ⟨env,shape,.inr truth⟩
  · rintro ⟨env,shape,truth⟩
    exact truth.elim (fun h => .inl ((first _).mpr ⟨env,shape,h⟩))
      (fun h => .inr ((second _).mpr ⟨env,shape,h⟩))

theorem imp (first : basis.Represents types p a) (second : basis.Represents types q b)
    (scope : Bound p types.length) : basis.Represents types (.imp p q)
      (basis.union (basis.difference (basis.assignments types) a) b) := by
  classical
  apply ((first.neg scope).or second).congr
  intro env
  change (¬eval E p env ∨ eval E q env) ↔ (eval E p env → eval E q env)
  constructor
  · rintro (missing | truth) antecedent
    · exact (missing antecedent).elim
    · exact truth
  · intro implication
    by_cases truth : eval E p env
    · exact .inr (implication truth)
    · exact .inl truth

theorem ex (type : Nat) (represented : basis.Represents (type::types) p a) :
    basis.Represents types (.ex p) (basis.range a) := by
  intro code
  rw [basis.mem_range]
  constructor
  · rintro ⟨value,member⟩
    obtain ⟨env,shape,truth⟩ := (represented _).mp member
    have tailShape := (basis.pair_injective shape).2
    refine ⟨fun i => env (i+1),tailShape,env 0,?_⟩
    have same : pushValue (fun i => env (i+1)) (env 0) = env := by
      funext i
      cases i <;> rfl
    simpa only [same] using truth
  · rintro ⟨env,rfl,x,truth⟩
    exact ⟨basis.raise (type+2*types.length) x,(represented _).mpr ⟨pushValue env x,rfl,truth⟩⟩

theorem all (type : Nat) (represented : basis.Represents (type::types) p a)
    (scope : Bound p (types.length+1)) : basis.Represents types (.all p)
      (basis.difference (basis.assignments types)
        (basis.range (basis.difference (basis.assignments (type::types)) a))) := by
  classical
  have existential := (represented.neg scope).ex type
  have negated := existential.neg (show Bound (.ex (.imp p .bot)) types.length from ⟨scope,trivial⟩)
  apply negated.congr
  intro env
  change (¬∃ x, ¬eval E p (pushValue env x)) ↔ ∀ x, eval E p (pushValue env x)
  simp

end Represents

theorem represents_bot (types : List Nat) : basis.Represents types .bot basis.empty := by
  intro code
  exact ⟨fun h => (basis.not_mem_empty code h).elim,fun ⟨_,_,h⟩ => h.elim⟩

def equalitySet (types : List Nat) (i j : Nat) : V :=
  basis.range (basis.inter (basis.projection types i) (basis.projection types j))

theorem represents_equality (types : List Nat) (i j : Nat)
    (hi : i < types.length) (hj : j < types.length) (sameType : types.getD i 0 = types.getD j 0) :
    basis.Represents types (.eq i j) (basis.equalitySet types i j) := by
  intro code
  rw [equalitySet,basis.mem_range]
  constructor
  · rintro ⟨value,member⟩
    obtain ⟨left,right⟩ := (basis.mem_inter _ _ _).mp member
    obtain ⟨env,shape⟩ := (basis.mem_projection types i hi _).mp left
    obtain ⟨rfl,rfl⟩ := basis.pair_injective shape
    have same := (basis.projection_at types j hj env _).mp right
    rw [sameType] at same
    exact ⟨env,rfl,basis.raise_injective _ same⟩
  · rintro ⟨env,rfl,values⟩
    refine ⟨basis.raise (types.getD i 0+2*types.length) (env i),(basis.mem_inter _ _ _).mpr
      ⟨(basis.projection_at types i hi env _).mpr rfl,(basis.projection_at types j hj env _).mpr ?_⟩⟩
    change env i = env j at values
    rw [sameType,values]

def membershipSet (types : List Nat) (i j : Nat) : V :=
  basis.range (basis.inter
    (basis.compose (basis.reverse (basis.relationIterate (types.getD j 0+2*types.length) basis.membershipRelation))
      (basis.projection types i)) (basis.projection types j))

theorem represents_membership (types : List Nat) (i j : Nat)
    (hi : i < types.length) (hj : j < types.length) (nextType : types.getD i 0 = types.getD j 0+1) :
    basis.Represents types (.mem i j) (basis.membershipSet types i j) := by
  have nextExponent : types.getD i 0+2*types.length = (types.getD j 0+2*types.length)+1 := by omega
  intro code
  rw [membershipSet,basis.mem_range]
  constructor
  · rintro ⟨value,member⟩
    obtain ⟨left,right⟩ := (basis.mem_inter _ _ _).mp member
    obtain ⟨env,shape⟩ := (basis.mem_projection types j hj _).mp right
    obtain ⟨rfl,rfl⟩ := basis.pair_injective shape
    obtain ⟨middle,edge,coordinate⟩ := (basis.pair_mem_compose _ _ _ _).mp left
    have same := (basis.projection_at types i hi env middle).mp coordinate
    rw [same,nextExponent] at edge
    have lowered := (basis.pair_mem_reverse _ _ _).mp edge
    exact ⟨env,rfl,(basis.pair_mem_membershipIterate _ _ _).mp lowered⟩
  · rintro ⟨env,rfl,member⟩
    refine ⟨basis.raise (types.getD j 0+2*types.length) (env j),(basis.mem_inter _ _ _).mpr
      ⟨(basis.pair_mem_compose _ _ _ _).mpr ?_,(basis.projection_at types j hj env _).mpr rfl⟩⟩
    refine ⟨basis.raise (types.getD i 0+2*types.length) (env i),?_,(basis.projection_at types i hi env _).mpr rfl⟩
    apply (basis.pair_mem_reverse _ _ _).mpr
    rw [nextExponent]
    exact (basis.pair_mem_membershipIterate _ _ _).mpr member

def compile (types : List Nat) : TypeAnnotatedFormula → V
  | .bot => basis.empty
  | .eq i j => basis.equalitySet types i j
  | .mem i j => basis.membershipSet types i j
  | .and p q => basis.inter (compile types p) (compile types q)
  | .or p q => basis.union (compile types p) (compile types q)
  | .imp p q => basis.union (basis.difference (basis.assignments types) (compile types p)) (compile types q)
  | .all type body => basis.difference (basis.assignments types)
      (basis.range (basis.difference (basis.assignments (type.toNat::types)) (compile (type.toNat::types) body)))
  | .ex type body => basis.range (compile (type.toNat::types) body)

theorem compile_represents (p : TypeAnnotatedFormula) (types : List Nat)
    (valid : p.ReverseValid types) : basis.Represents types p.formula (basis.compile types p) := by
  induction p generalizing types with
  | bot => exact basis.represents_bot types
  | mem i j => exact basis.represents_membership types i j valid.1 valid.2.1 valid.2.2
  | eq i j => exact basis.represents_equality types i j valid.1 valid.2.1 valid.2.2
  | and p q hp hq => exact (hp types valid.1).and (hq types valid.2) valid.2.bound
  | or p q hp hq => exact (hp types valid.1).or (hq types valid.2)
  | imp p q hp hq => exact (hp types valid.1).imp (hq types valid.2) valid.1.bound
  | all type body ih => exact (ih (type.toNat::types) valid).all type.toNat valid.bound
  | ex type body ih => exact (ih (type.toNat::types) valid).ex type.toNat

end OpenTuring.Theory.NF.FiniteBasis
