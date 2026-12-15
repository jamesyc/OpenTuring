module
public import OpenTuring.Theory.NF.FiniteBasis

/-! Relational operations derived from the thirteen finite NF requirements.
All displayed sets are explicit finite expressions in the basis operations. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteBasis
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.FirstOrder.Internal
variable {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E)

def empty : V := basis.inter basis.singletonClass (basis.compl basis.singletonClass)
def universal : V := basis.compl basis.empty
def difference (x y : V) : V := basis.inter x (basis.compl y)
def pairs : V := basis.rightCylinder basis.universal
def reverse (r : V) : V := basis.inter (basis.converse r) basis.pairs
def product (x y : V) : V := basis.inter (basis.reverse (basis.rightCylinder x)) (basis.rightCylinder y)
def relationLift (r : V) : V := basis.inter (basis.liftPair r) (basis.product basis.singletonClass basis.singletonClass)
def range (r : V) : V := basis.compl (basis.allSlice (basis.compl (basis.relationLift r)))
def domain (r : V) : V := basis.range (basis.reverse r)
def singletons (x : V) : V := basis.range (basis.relationLift (basis.rightCylinder x))
def desingletons (x : V) : V := basis.allSlice (basis.rightCylinder x)
def identity : V := basis.inter (basis.inter basis.subsetRelation basis.pairs) (basis.reverse basis.subsetRelation)
def membershipRelation : V := basis.inter basis.subsetRelation (basis.product basis.singletonClass basis.universal)
def triples : V := basis.product (basis.singletons basis.singletonClass) basis.pairs
def secondLift (r : V) : V := basis.inter (basis.liftSecond r) basis.triples
def firstLift (r : V) : V := basis.inter (basis.liftFirst r) basis.triples
def compose (r s : V) : V := basis.range (basis.inter (basis.firstLift (basis.reverse r)) (basis.secondLift s))

theorem not_mem_empty (x : V) : ¬E x basis.empty := by
  intro member
  obtain ⟨yes, no⟩ := (basis.mem_inter _ _ _).mp member
  exact (basis.mem_compl _ _).mp no yes

theorem mem_universal (x : V) : E x basis.universal :=
  (basis.mem_compl _ _).mpr (basis.not_mem_empty x)

theorem mem_difference (x y z : V) : E z (basis.difference x y) ↔ E z x ∧ ¬E z y :=
  (basis.mem_inter _ _ _).trans (and_congr Iff.rfl (basis.mem_compl _ _))

theorem mem_pairs (p : V) : E p basis.pairs ↔ ∃ a b, p = basis.pair a b := by
  exact (basis.mem_rightCylinder _ _).trans
    ⟨fun ⟨a,b,shape,_⟩ => ⟨a,b,shape⟩,
      fun ⟨a,b,shape⟩ => ⟨a,b,shape,basis.mem_universal b⟩⟩

theorem pair_mem_pairs (a b : V) : E (basis.pair a b) basis.pairs :=
  (basis.mem_pairs _).mpr ⟨a,b,rfl⟩

theorem mem_reverse (r p : V) : E p (basis.reverse r) ↔
    ∃ a b, p = basis.pair a b ∧ E (basis.pair b a) r := by
  rw [reverse, basis.mem_inter, basis.mem_pairs]
  constructor
  · rintro ⟨member,a,b,rfl⟩
    exact ⟨a,b,rfl,(basis.mem_converse _ _ _).mp member⟩
  · rintro ⟨a,b,rfl,member⟩
    exact ⟨(basis.mem_converse _ _ _).mpr member,a,b,rfl⟩

theorem pair_mem_reverse (r a b : V) : E (basis.pair a b) (basis.reverse r) ↔ E (basis.pair b a) r := by
  rw [reverse, basis.mem_inter]
  exact ⟨fun h => (basis.mem_converse _ _ _).mp h.1,
    fun h => ⟨(basis.mem_converse _ _ _).mpr h,basis.pair_mem_pairs a b⟩⟩

theorem pair_mem_rightCylinder (x a b : V) : E (basis.pair a b) (basis.rightCylinder x) ↔ E b x := by
  rw [basis.mem_rightCylinder]
  constructor
  · rintro ⟨c,d,same,member⟩
    exact (basis.pair_injective same).2 ▸ member
  · intro member
    exact ⟨a,b,rfl,member⟩

theorem mem_product (x y p : V) : E p (basis.product x y) ↔
    ∃ a b, p = basis.pair a b ∧ E a x ∧ E b y := by
  rw [product, basis.mem_inter, basis.mem_reverse]
  constructor
  · rintro ⟨⟨a,b,rfl,member⟩,other⟩
    exact ⟨a,b,rfl,(basis.pair_mem_rightCylinder _ _ _).mp member,
      (basis.pair_mem_rightCylinder _ _ _).mp other⟩
  · rintro ⟨a,b,rfl,ha,hb⟩
    exact ⟨⟨a,b,rfl,(basis.pair_mem_rightCylinder _ _ _).mpr ha⟩,
      (basis.pair_mem_rightCylinder _ _ _).mpr hb⟩

theorem pair_mem_product (x y a b : V) :
    E (basis.pair a b) (basis.product x y) ↔ E a x ∧ E b y := by
  rw [basis.mem_product]
  constructor
  · rintro ⟨c,d,same,hc,hd⟩
    obtain ⟨rfl,rfl⟩ := basis.pair_injective same
    exact ⟨hc,hd⟩
  · rintro ⟨ha,hb⟩
    exact ⟨a,b,rfl,ha,hb⟩

theorem mem_relationLift (r p : V) : E p (basis.relationLift r) ↔
    ∃ a b, p = basis.pair (basis.singleton a) (basis.singleton b) ∧ E (basis.pair a b) r := by
  rw [relationLift, basis.mem_inter, basis.mem_product]
  constructor
  · rintro ⟨member,a,b,rfl,ha,hb⟩
    obtain ⟨a,rfl⟩ := (basis.mem_singletonClass _).mp ha
    obtain ⟨b,rfl⟩ := (basis.mem_singletonClass _).mp hb
    exact ⟨a,b,rfl,(basis.mem_liftPair _ _ _).mp member⟩
  · rintro ⟨a,b,rfl,member⟩
    exact ⟨(basis.mem_liftPair _ _ _).mpr member,_,_,rfl,
      (basis.mem_singletonClass _).mpr ⟨a,rfl⟩,(basis.mem_singletonClass _).mpr ⟨b,rfl⟩⟩

theorem pair_mem_relationLift (r a b : V) :
    E (basis.pair (basis.singleton a) (basis.singleton b)) (basis.relationLift r) ↔ E (basis.pair a b) r := by
  rw [relationLift, basis.mem_inter]
  exact ⟨fun h => (basis.mem_liftPair _ _ _).mp h.1,
    fun h => ⟨(basis.mem_liftPair _ _ _).mpr h,(basis.pair_mem_product _ _ _ _).mpr
      ⟨(basis.mem_singletonClass _).mpr ⟨a,rfl⟩,(basis.mem_singletonClass _).mpr ⟨b,rfl⟩⟩⟩⟩

theorem mem_range (r p : V) : E p (basis.range r) ↔ ∃ a, E (basis.pair a p) r := by
  classical
  rw [range, basis.mem_compl, basis.mem_allSlice]
  constructor
  · intro member
    apply Classical.byContradiction
    intro denied
    apply member
    intro q
    apply (basis.mem_compl _ _).mpr
    intro lifted
    obtain ⟨a,b,shape,edge⟩ := (basis.mem_relationLift _ _).mp lifted
    have same : p = b := basis.singleton_injective (basis.pair_injective shape).2
    exact denied ⟨a,same.symm ▸ edge⟩
  · rintro ⟨a,edge⟩ denied
    exact (basis.mem_compl _ _).mp (denied (basis.singleton a))
      ((basis.pair_mem_relationLift _ _ _).mpr edge)

theorem mem_domain (r p : V) : E p (basis.domain r) ↔ ∃ b, E (basis.pair p b) r := by
  rw [domain, basis.mem_range]
  exact exists_congr (fun b => basis.pair_mem_reverse r b p)

theorem mem_singletons (x p : V) : E p (basis.singletons x) ↔ ∃ a, p = basis.singleton a ∧ E a x := by
  rw [singletons, basis.mem_range]
  constructor
  · rintro ⟨q,member⟩
    obtain ⟨a,b,same,edge⟩ := (basis.mem_relationLift _ _).mp member
    exact ⟨b,(basis.pair_injective same).2,(basis.pair_mem_rightCylinder _ _ _).mp edge⟩
  · rintro ⟨a,rfl,member⟩
    obtain ⟨q⟩ := basis.nonempty
    exact ⟨basis.singleton q,(basis.pair_mem_relationLift _ _ _).mpr
      ((basis.pair_mem_rightCylinder _ _ _).mpr member)⟩

theorem mem_desingletons (x p : V) : E p (basis.desingletons x) ↔ E (basis.singleton p) x := by
  rw [desingletons, basis.mem_allSlice]
  constructor
  · intro h
    obtain ⟨q⟩ := basis.nonempty
    exact (basis.pair_mem_rightCylinder _ _ _).mp (h q)
  · intro h q
    exact (basis.pair_mem_rightCylinder _ _ _).mpr h

theorem pair_mem_identity (a b : V) : E (basis.pair a b) basis.identity ↔ a = b := by
  rw [identity, basis.mem_inter, basis.mem_inter, basis.mem_subsetRelation, basis.pair_mem_reverse,
    basis.mem_subsetRelation]
  constructor
  · rintro ⟨⟨ab,_⟩,ba⟩
    exact basis.extensional a b (fun p => ⟨ab p,ba p⟩)
  · rintro rfl
    exact ⟨⟨fun _ h => h,basis.pair_mem_pairs a a⟩,fun _ h => h⟩

theorem mem_identity (p : V) : E p basis.identity ↔ ∃ a, p = basis.pair a a := by
  constructor
  · intro member
    obtain ⟨a,b,rfl⟩ := (basis.mem_pairs _).mp ((basis.mem_inter _ _ _).mp ((basis.mem_inter _ _ _).mp member).1).2
    obtain rfl := (basis.pair_mem_identity _ _).mp member
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact (basis.pair_mem_identity _ _).mpr rfl

theorem singleton_subset_iff (a b : V) : (∀ x, E x (basis.singleton a) → E x b) ↔ E a b := by
  constructor
  · intro h
    exact h a ((basis.mem_singleton a a).mpr rfl)
  · intro h x member
    exact (basis.mem_singleton a x).mp member ▸ h

theorem mem_membershipRelation (p : V) : E p basis.membershipRelation ↔
    ∃ a b, p = basis.pair (basis.singleton a) b ∧ E a b := by
  rw [membershipRelation,basis.mem_inter,basis.mem_product]
  constructor
  · rintro ⟨member,c,b,rfl,hc,_⟩
    obtain ⟨a,rfl⟩ := (basis.mem_singletonClass _).mp hc
    exact ⟨a,b,rfl,(basis.singleton_subset_iff _ _).mp ((basis.mem_subsetRelation _ _).mp member)⟩
  · rintro ⟨a,b,rfl,member⟩
    exact ⟨(basis.mem_subsetRelation _ _).mpr ((basis.singleton_subset_iff _ _).mpr member),
      _,_,rfl,(basis.mem_singletonClass _).mpr ⟨a,rfl⟩,basis.mem_universal b⟩

theorem mem_triples (p : V) : E p basis.triples ↔
    ∃ a b c, p = basis.pair (basis.singleton (basis.singleton a)) (basis.pair b c) := by
  rw [triples,basis.mem_product]
  constructor
  · rintro ⟨x,y,rfl,hx,hy⟩
    obtain ⟨z,rfl,hz⟩ := (basis.mem_singletons _ _).mp hx
    obtain ⟨a,rfl⟩ := (basis.mem_singletonClass _).mp hz
    obtain ⟨b,c,rfl⟩ := (basis.mem_pairs _).mp hy
    exact ⟨a,b,c,rfl⟩
  · rintro ⟨a,b,c,rfl⟩
    exact ⟨_,_,rfl,(basis.mem_singletons _ _).mpr
      ⟨_,rfl,(basis.mem_singletonClass _).mpr ⟨a,rfl⟩⟩,basis.pair_mem_pairs b c⟩

theorem mem_secondLift (r p : V) : E p (basis.secondLift r) ↔
    ∃ a b c, p = basis.pair (basis.singleton (basis.singleton a)) (basis.pair b c) ∧ E (basis.pair a c) r := by
  rw [secondLift,basis.mem_inter,basis.mem_triples]
  constructor
  · rintro ⟨member,a,b,c,rfl⟩
    exact ⟨a,b,c,rfl,(basis.mem_liftSecond _ _ _ _).mp member⟩
  · rintro ⟨a,b,c,rfl,member⟩
    exact ⟨(basis.mem_liftSecond _ _ _ _).mpr member,a,b,c,rfl⟩

theorem mem_firstLift (r p : V) : E p (basis.firstLift r) ↔
    ∃ a b c, p = basis.pair (basis.singleton (basis.singleton a)) (basis.pair b c) ∧ E (basis.pair a b) r := by
  rw [firstLift,basis.mem_inter,basis.mem_triples]
  constructor
  · rintro ⟨member,a,b,c,rfl⟩
    exact ⟨a,b,c,rfl,(basis.mem_liftFirst _ _ _ _).mp member⟩
  · rintro ⟨a,b,c,rfl,member⟩
    exact ⟨(basis.mem_liftFirst _ _ _ _).mpr member,a,b,c,rfl⟩

theorem mem_compose (r s p : V) : E p (basis.compose r s) ↔
    ∃ a b c, p = basis.pair a c ∧ E (basis.pair a b) r ∧ E (basis.pair b c) s := by
  rw [compose,basis.mem_range]
  constructor
  · rintro ⟨q,member⟩
    obtain ⟨first,second⟩ := (basis.mem_inter _ _ _).mp member
    obtain ⟨b,a,c,shape,edge⟩ := (basis.mem_firstLift _ _).mp first
    obtain ⟨b',a',c',shape',edge'⟩ := (basis.mem_secondLift _ _).mp second
    obtain ⟨rfl,rfl⟩ := basis.pair_injective shape
    obtain ⟨sameB,sameAC⟩ := basis.pair_injective shape'
    have same : b = b' := basis.singleton_injective (basis.singleton_injective sameB)
    obtain ⟨sameA,sameC⟩ := basis.pair_injective sameAC
    subst b'
    subst a'
    subst c'
    exact ⟨a,b,c,rfl,(basis.pair_mem_reverse _ _ _).mp edge,edge'⟩
  · rintro ⟨a,b,c,rfl,first,second⟩
    exact ⟨basis.singleton (basis.singleton b),(basis.mem_inter _ _ _).mpr
      ⟨(basis.mem_firstLift _ _).mpr ⟨b,a,c,rfl,(basis.pair_mem_reverse _ _ _).mpr first⟩,
        (basis.mem_secondLift _ _).mpr ⟨b,a,c,rfl,second⟩⟩⟩

theorem pair_mem_compose (r s a c : V) : E (basis.pair a c) (basis.compose r s) ↔
    ∃ b, E (basis.pair a b) r ∧ E (basis.pair b c) s := by
  rw [basis.mem_compose]
  constructor
  · rintro ⟨a',b,c',same,first,second⟩
    obtain ⟨rfl,rfl⟩ := basis.pair_injective same
    exact ⟨b,first,second⟩
  · rintro ⟨b,first,second⟩
    exact ⟨a,b,c,rfl,first,second⟩

end OpenTuring.Theory.NF.FiniteBasis
