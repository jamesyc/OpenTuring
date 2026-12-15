module
public import OpenTuring.Theory.NF.FiniteAxioms.NativeOperations

/-! Exact raw-native forms of the derived finite relation identities.
Only guarded expressions are compared with the quotient operations. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms

namespace Signature
variable {A : Type u} (s : Signature A)
def emptySet : A := s.inter s.singletonClass (s.compl s.singletonClass)
def universal : A := s.compl s.emptySet
def difference (x y : A) : A := s.inter x (s.compl y)
def pairs : A := s.rightCylinder s.universal
def reverse (r : A) : A := s.inter (s.converse r) s.pairs
def product (x y : A) : A := s.inter (s.reverse (s.rightCylinder x)) (s.rightCylinder y)
def relationLift (r : A) : A := s.inter (s.liftPair r) (s.product s.singletonClass s.singletonClass)
def range (r : A) : A := s.compl (s.allSlice (s.compl (s.relationLift r)))
def domain (r : A) : A := s.range (s.reverse r)
def singletons (x : A) : A := s.range (s.relationLift (s.rightCylinder x))
def desingletons (x : A) : A := s.allSlice (s.rightCylinder x)
def identity : A := s.inter (s.inter s.subsetRelation s.pairs) (s.reverse s.subsetRelation)
def membershipRelation : A := s.inter s.subsetRelation (s.product s.singletonClass s.universal)
def triples : A := s.product (s.singletons s.singletonClass) s.pairs
def secondLift (r : A) : A := s.inter (s.liftSecond r) s.triples
def firstLift (r : A) : A := s.inter (s.liftFirst r) s.triples
def compose (r t : A) : A := s.range (s.inter (s.firstLift (s.reverse r)) (s.secondLift t))
def union (x y : A) : A := s.compl (s.inter (s.compl x) (s.compl y))
end Signature

namespace CoreLaws
open FiniteBasis.Reified
variable {A : Type u} {s : Signature A} (laws : CoreLaws s)
include laws

@[simp] theorem basis_singleton_inj (x : A) :
    laws.finiteBasis.singleton (laws.inj x) = laws.inj (s.singleton x) := rfl

@[simp] theorem basis_pair_inj (x y : A) :
    laws.finiteBasis.pair (laws.inj x) (laws.inj y) = laws.inj (s.pair x y) := rfl

theorem exists_quotient (P : laws.Space → Prop) : (∃ x, P x) ↔ ∃ x, P (laws.inj x) := by
  constructor
  · rintro ⟨x,property⟩
    obtain ⟨y,rfl⟩ := laws.representative x
    exact ⟨y,property⟩
  · rintro ⟨x,property⟩
    exact ⟨laws.inj x,property⟩

theorem forall_quotient (P : laws.Space → Prop) : (∀ x, P x) ↔ ∀ x, P (laws.inj x) := by
  constructor
  · exact fun h x => h (laws.inj x)
  · intro h x
    obtain ⟨y,rfl⟩ := laws.representative x
    exact h y

theorem inj_emptySet : laws.inj s.emptySet = laws.finiteBasis.empty :=
  NativeTerms.qeval_empty laws (n := 0) Fin.elim0
theorem inj_universal : laws.inj s.universal = laws.finiteBasis.universal :=
  NativeTerms.qeval_universal laws (n := 0) Fin.elim0
theorem inj_difference (x y : A) :
    laws.inj (s.difference x y) = laws.finiteBasis.difference (laws.inj x) (laws.inj y) :=
  NativeTerms.qeval_difference laws ![x,y] (.bvar 0) (.bvar 1)
theorem inj_pairs : laws.inj s.pairs = laws.finiteBasis.pairs :=
  NativeTerms.qeval_pairs laws (n := 0) Fin.elim0
theorem inj_reverse (r : A) : laws.inj (s.reverse r) = laws.finiteBasis.reverse (laws.inj r) :=
  NativeTerms.qeval_reverse laws ![r] (.bvar 0)
theorem inj_product (x y : A) :
    laws.inj (s.product x y) = laws.finiteBasis.product (laws.inj x) (laws.inj y) :=
  NativeTerms.qeval_product laws ![x,y] (.bvar 0) (.bvar 1)
theorem inj_relationLift (r : A) :
    laws.inj (s.relationLift r) = laws.finiteBasis.relationLift (laws.inj r) :=
  NativeTerms.qeval_relationLift laws ![r] (.bvar 0)
theorem inj_range (r : A) : laws.inj (s.range r) = laws.finiteBasis.range (laws.inj r) :=
  NativeTerms.qeval_range laws ![r] (.bvar 0)
theorem inj_domain (r : A) : laws.inj (s.domain r) = laws.finiteBasis.domain (laws.inj r) :=
  NativeTerms.qeval_domain laws ![r] (.bvar 0)
theorem inj_singletons (r : A) : laws.inj (s.singletons r) = laws.finiteBasis.singletons (laws.inj r) :=
  NativeTerms.qeval_singletons laws ![r] (.bvar 0)
theorem inj_desingletons (r : A) : laws.inj (s.desingletons r) = laws.finiteBasis.desingletons (laws.inj r) :=
  NativeTerms.qeval_desingletons laws ![r] (.bvar 0)
theorem inj_identity : laws.inj s.identity = laws.finiteBasis.identity :=
  NativeTerms.qeval_identity laws (n := 0) Fin.elim0
theorem inj_membershipRelation : laws.inj s.membershipRelation = laws.finiteBasis.membershipRelation :=
  NativeTerms.qeval_membershipRelation laws (n := 0) Fin.elim0
theorem inj_triples : laws.inj s.triples = laws.finiteBasis.triples :=
  NativeTerms.qeval_triples laws (n := 0) Fin.elim0
theorem inj_secondLift (r : A) : laws.inj (s.secondLift r) = laws.finiteBasis.secondLift (laws.inj r) :=
  NativeTerms.qeval_secondLift laws ![r] (.bvar 0)
theorem inj_firstLift (r : A) : laws.inj (s.firstLift r) = laws.finiteBasis.firstLift (laws.inj r) :=
  NativeTerms.qeval_firstLift laws ![r] (.bvar 0)
theorem inj_compose (r t : A) :
    laws.inj (s.compose r t) = laws.finiteBasis.compose (laws.inj r) (laws.inj t) :=
  NativeTerms.qeval_compose laws ![r,t] (.bvar 0) (.bvar 1)
theorem inj_union (x y : A) :
    laws.inj (s.union x y) = laws.finiteBasis.union (laws.inj x) (laws.inj y) :=
  NativeTerms.qeval_union laws ![x,y] (.bvar 0) (.bvar 1)

theorem raw_singleton_eq (x y : A) : s.equal (s.singleton x) (s.singleton y) ↔ s.equal x y :=
  laws.inj_eq.symm.trans (laws.finiteBasis.singleton_eq_iff.trans laws.inj_eq)

theorem raw_pair_eq (a b c d : A) :
    s.equal (s.pair a b) (s.pair c d) ↔ s.equal a c ∧ s.equal b d :=
  laws.inj_eq.symm.trans (laws.finiteBasis.pair_eq_iff.trans (and_congr laws.inj_eq laws.inj_eq))

theorem raw_mem_pairs (p : A) : s.member p s.pairs ↔ ∃ a b, s.equal p (s.pair a b) := by
  rw [←laws.membership_inj,laws.inj_pairs]
  simpa only [laws.exists_quotient,laws.basis_pair_inj,laws.inj_eq] using laws.finiteBasis.mem_pairs (laws.inj p)

theorem raw_mem_reverse (r p : A) : s.member p (s.reverse r) ↔
    ∃ a b, s.equal p (s.pair a b) ∧ s.member (s.pair b a) r := by
  rw [←laws.membership_inj,laws.inj_reverse]
  simpa only [laws.exists_quotient,laws.basis_pair_inj,laws.inj_eq,laws.membership_inj] using
    laws.finiteBasis.mem_reverse (laws.inj r) (laws.inj p)

theorem raw_pair_mem_reverse (r a b : A) :
    s.member (s.pair a b) (s.reverse r) ↔ s.member (s.pair b a) r := by
  rw [←laws.membership_inj,laws.inj_reverse]
  exact laws.finiteBasis.pair_mem_reverse (laws.inj r) (laws.inj a) (laws.inj b)

theorem raw_pair_mem_rightCylinder (x a b : A) :
    s.member (s.pair a b) (s.rightCylinder x) ↔ s.member b x := by
  rw [←laws.membership_inj,laws.inj_rightCylinder]
  exact laws.finiteBasis.pair_mem_rightCylinder (laws.inj x) (laws.inj a) (laws.inj b)

theorem raw_mem_product (x y p : A) : s.member p (s.product x y) ↔
    ∃ a b, s.equal p (s.pair a b) ∧ s.member a x ∧ s.member b y := by
  rw [←laws.membership_inj,laws.inj_product]
  simpa only [laws.exists_quotient,laws.basis_pair_inj,laws.inj_eq,laws.membership_inj] using
    laws.finiteBasis.mem_product (laws.inj x) (laws.inj y) (laws.inj p)

theorem raw_pair_mem_product (x y a b : A) :
    s.member (s.pair a b) (s.product x y) ↔ s.member a x ∧ s.member b y := by
  rw [←laws.membership_inj,laws.inj_product]
  exact laws.finiteBasis.pair_mem_product (laws.inj x) (laws.inj y) (laws.inj a) (laws.inj b)

theorem raw_mem_relationLift (r p : A) : s.member p (s.relationLift r) ↔
    ∃ a b, s.equal p (s.pair (s.singleton a) (s.singleton b)) ∧ s.member (s.pair a b) r := by
  rw [←laws.membership_inj,laws.inj_relationLift]
  simpa only [laws.exists_quotient,laws.basis_singleton_inj,laws.basis_pair_inj,laws.inj_eq,laws.membership_inj] using
    laws.finiteBasis.mem_relationLift (laws.inj r) (laws.inj p)

theorem raw_pair_mem_relationLift (r a b : A) :
    s.member (s.pair (s.singleton a) (s.singleton b)) (s.relationLift r) ↔ s.member (s.pair a b) r := by
  rw [←laws.membership_inj,laws.inj_relationLift]
  exact laws.finiteBasis.pair_mem_relationLift (laws.inj r) (laws.inj a) (laws.inj b)

theorem raw_mem_range (r p : A) : s.member p (s.range r) ↔ ∃ a, s.member (s.pair a p) r := by
  rw [←laws.membership_inj,laws.inj_range]
  simpa only [laws.exists_quotient,laws.basis_pair_inj,laws.membership_inj] using
    laws.finiteBasis.mem_range (laws.inj r) (laws.inj p)

theorem raw_mem_domain (r p : A) : s.member p (s.domain r) ↔ ∃ a, s.member (s.pair p a) r := by
  rw [←laws.membership_inj,laws.inj_domain]
  simpa only [laws.exists_quotient,laws.basis_pair_inj,laws.membership_inj] using
    laws.finiteBasis.mem_domain (laws.inj r) (laws.inj p)

theorem raw_mem_singletons (x p : A) : s.member p (s.singletons x) ↔
    ∃ a, s.equal p (s.singleton a) ∧ s.member a x := by
  rw [←laws.membership_inj,laws.inj_singletons]
  simpa only [laws.exists_quotient,laws.basis_singleton_inj,laws.inj_eq,laws.membership_inj] using
    laws.finiteBasis.mem_singletons (laws.inj x) (laws.inj p)

theorem raw_singleton_mem_singletons (x a : A) :
    s.member (s.singleton a) (s.singletons x) ↔ s.member a x := by
  rw [laws.raw_mem_singletons]
  constructor
  · rintro ⟨b,same,member⟩
    exact (laws.member_congr ((laws.raw_singleton_eq a b).mp same) (laws.e1 x)).mpr member
  · intro member
    exact ⟨a,laws.e1 _,member⟩

theorem raw_mem_desingletons (x p : A) :
    s.member p (s.desingletons x) ↔ s.member (s.singleton p) x := by
  rw [←laws.membership_inj,laws.inj_desingletons]
  exact laws.finiteBasis.mem_desingletons (laws.inj x) (laws.inj p)

theorem raw_pair_mem_identity (a b : A) : s.member (s.pair a b) s.identity ↔ s.equal a b := by
  rw [←laws.membership_inj,laws.inj_identity]
  exact (laws.finiteBasis.pair_mem_identity (laws.inj a) (laws.inj b)).trans laws.inj_eq

theorem raw_mem_identity (p : A) : s.member p s.identity ↔ ∃ a, s.equal p (s.pair a a) := by
  rw [←laws.membership_inj,laws.inj_identity]
  simpa only [laws.exists_quotient,laws.basis_pair_inj,laws.inj_eq] using laws.finiteBasis.mem_identity (laws.inj p)

theorem raw_mem_membershipRelation (p : A) : s.member p s.membershipRelation ↔
    ∃ a b, s.equal p (s.pair (s.singleton a) b) ∧ s.member a b := by
  rw [←laws.membership_inj,laws.inj_membershipRelation]
  simpa only [laws.exists_quotient,laws.basis_singleton_inj,laws.basis_pair_inj,laws.inj_eq,laws.membership_inj] using
    laws.finiteBasis.mem_membershipRelation (laws.inj p)

theorem raw_pair_mem_membershipRelation (a b : A) :
    s.member (s.pair (s.singleton a) b) s.membershipRelation ↔ s.member a b := by
  rw [laws.raw_mem_membershipRelation]
  constructor
  · rintro ⟨c,d,same,member⟩
    have pieces := (laws.raw_pair_eq (s.singleton a) b (s.singleton c) d).mp same
    exact (laws.member_congr ((laws.raw_singleton_eq a c).mp pieces.1) pieces.2).mpr member
  · intro member
    exact ⟨a,b,laws.e1 _,member⟩

theorem raw_mem_triples (p : A) : s.member p s.triples ↔
    ∃ a b c, s.equal p (s.pair (s.singleton (s.singleton a)) (s.pair b c)) := by
  rw [←laws.membership_inj,laws.inj_triples]
  simpa only [laws.exists_quotient,laws.basis_singleton_inj,laws.basis_pair_inj,laws.inj_eq] using
    laws.finiteBasis.mem_triples (laws.inj p)

theorem raw_mem_secondLift (r p : A) : s.member p (s.secondLift r) ↔
    ∃ a b c, s.equal p (s.pair (s.singleton (s.singleton a)) (s.pair b c)) ∧ s.member (s.pair a c) r := by
  rw [←laws.membership_inj,laws.inj_secondLift]
  simpa only [laws.exists_quotient,laws.basis_singleton_inj,laws.basis_pair_inj,laws.inj_eq,laws.membership_inj] using
    laws.finiteBasis.mem_secondLift (laws.inj r) (laws.inj p)

theorem raw_mem_firstLift (r p : A) : s.member p (s.firstLift r) ↔
    ∃ a b c, s.equal p (s.pair (s.singleton (s.singleton a)) (s.pair b c)) ∧ s.member (s.pair a b) r := by
  rw [←laws.membership_inj,laws.inj_firstLift]
  simpa only [laws.exists_quotient,laws.basis_singleton_inj,laws.basis_pair_inj,laws.inj_eq,laws.membership_inj] using
    laws.finiteBasis.mem_firstLift (laws.inj r) (laws.inj p)

theorem raw_mem_compose (r t p : A) : s.member p (s.compose r t) ↔
    ∃ a b c, s.equal p (s.pair a c) ∧ s.member (s.pair a b) r ∧ s.member (s.pair b c) t := by
  rw [←laws.membership_inj,laws.inj_compose]
  simpa only [laws.exists_quotient,laws.basis_pair_inj,laws.inj_eq,laws.membership_inj] using
    laws.finiteBasis.mem_compose (laws.inj r) (laws.inj t) (laws.inj p)

theorem raw_pair_mem_compose (r t a c : A) : s.member (s.pair a c) (s.compose r t) ↔
    ∃ b, s.member (s.pair a b) r ∧ s.member (s.pair b c) t := by
  rw [←laws.membership_inj,laws.inj_compose]
  simpa only [laws.exists_quotient,laws.basis_pair_inj,laws.membership_inj] using
    laws.finiteBasis.pair_mem_compose (laws.inj r) (laws.inj t) (laws.inj a) (laws.inj c)

end CoreLaws
end OpenTuring.Theory.NF.FiniteAxioms
