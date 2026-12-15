module
public import OpenTuring.SetTheory.Membership.Bijection

/-! The thirteen finite set-theoretic requirements used by the NF
comprehension compiler. These are concrete elementary operation laws;
stratified comprehension is a theorem of their later clients, not a field
of this interface. No Cantorian axiom is present. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.FirstOrder.Internal

def kuratowski {V : Type u} (singleton : V → V) (unordered : V → V → V)
    (x y : V) : V := unordered (singleton x) (unordered x y)

structure FiniteBasis {V : Type u} (E : V → V → Prop) where
  nonempty : Nonempty V
  extensional : Extensional E
  singleton : V → V
  unordered : V → V → V
  inter : V → V → V
  compl : V → V
  liftPair : V → V
  liftSecond : V → V
  liftFirst : V → V
  rightCylinder : V → V
  allSlice : V → V
  converse : V → V
  singletonClass : V
  subsetRelation : V
  mem_singleton : ∀ x y, E y (singleton x) ↔ y = x
  mem_unordered : ∀ x y z, E z (unordered x y) ↔ z = x ∨ z = y
  mem_inter : ∀ x y z, E z (inter x y) ↔ E z x ∧ E z y
  mem_compl : ∀ x y, E y (compl x) ↔ ¬E y x
  mem_liftPair : ∀ x p q,
    E (kuratowski singleton unordered (singleton p) (singleton q)) (liftPair x) ↔
      E (kuratowski singleton unordered p q) x
  mem_liftSecond : ∀ x p q r,
    E (kuratowski singleton unordered (singleton (singleton p))
      (kuratowski singleton unordered q r)) (liftSecond x) ↔
      E (kuratowski singleton unordered p r) x
  mem_liftFirst : ∀ x p q r,
    E (kuratowski singleton unordered (singleton (singleton p))
      (kuratowski singleton unordered q r)) (liftFirst x) ↔
      E (kuratowski singleton unordered p q) x
  mem_rightCylinder : ∀ x p, E p (rightCylinder x) ↔
    ∃ q r, p = kuratowski singleton unordered q r ∧ E r x
  mem_allSlice : ∀ x p, E p (allSlice x) ↔
    ∀ q, E (kuratowski singleton unordered q (singleton p)) x
  mem_converse : ∀ x p q,
    E (kuratowski singleton unordered p q) (converse x) ↔
      E (kuratowski singleton unordered q p) x
  mem_singletonClass : ∀ p, E p singletonClass ↔ ∃ q, p = singleton q
  mem_subsetRelation : ∀ p q,
    E (kuratowski singleton unordered p q) subsetRelation ↔ ∀ r, E r p → E r q

namespace FiniteBasis
variable {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E)

abbrev pair (x y : V) : V := kuratowski basis.singleton basis.unordered x y

theorem singleton_spec (x : V) : Pair E x x (basis.singleton x) :=
  fun y => (basis.mem_singleton x y).trans ⟨fun h => .inl h, fun h => h.elim id id⟩

theorem unordered_spec (x y : V) : Pair E x y (basis.unordered x y) :=
  basis.mem_unordered x y

theorem pair_spec (x y : V) : OrderedPair E x y (basis.pair x y) :=
  ⟨basis.singleton x, basis.unordered x y, basis.singleton_spec x,
    basis.unordered_spec x y, basis.unordered_spec _ _⟩

theorem pair_injective {x y a b : V} (same : basis.pair x y = basis.pair a b) :
    x = a ∧ y = b := by
  have first := basis.pair_spec x y
  rw [same] at first
  exact orderedPair_injective first (basis.pair_spec a b)

theorem pair_eq_iff {x y a b : V} : basis.pair x y = basis.pair a b ↔ x = a ∧ y = b :=
  ⟨basis.pair_injective, fun ⟨h, k⟩ => by cases h; cases k; rfl⟩

theorem singleton_injective {x y : V} (same : basis.singleton x = basis.singleton y) : x = y := by
  have member := (basis.mem_singleton x x).mpr rfl
  rw [same] at member
  exact (basis.mem_singleton y x).mp member

theorem singleton_eq_iff {x y : V} : basis.singleton x = basis.singleton y ↔ x = y :=
  ⟨basis.singleton_injective, congrArg basis.singleton⟩

include basis in
theorem pairing : OpenTuring.SetTheory.Membership.Pairing E :=
  fun x y => ⟨basis.unordered x y, basis.unordered_spec x y⟩

end FiniteBasis
end OpenTuring.Theory.NF
