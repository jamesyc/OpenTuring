module
public import OpenTuring.Theory.NF.FiniteBasis
public import OpenTuring.Theory.NF.FiniteAxioms.OperationTag

/-! The twenty-two elementary clauses for the finite NF basis. Equality is
an explicit relation. Only singleton and unordered-pair constructors descend
as operations on its quotient; all other witnesses use representatives. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms

/-- Shared wire vocabulary for both presentations, so inclusion of the
twenty-two core clauses in the forty clauses is literal. Pure clients can use
`Signature.ofCore`; no law is imposed on the other operations by `CoreLaws`. -/
structure Signature (A : Type u) where
  zero : A
  function : Fin 32 → A → A → A
  equal : A → A → Prop
  member : A → A → Prop

namespace Signature
variable {A : Type u}

/-- The twenty-two pure clauses use exactly the first eighteen binary slots.
Fill the rest with the distinguished constant, without requiring any optional
witnesses or claiming that the padded signature satisfies the extension. -/
def ofCore (zero : A) (operations : Fin 18 → A → A → A)
    (equal member : A → A → Prop) : Signature A where
  zero := zero
  function i := if h : i.val < 18 then operations ⟨i.val,h⟩ else fun _ _ => zero
  equal := equal
  member := member

theorem ofCore_function (zero : A) (operations : Fin 18 → A → A → A)
    (equal member : A → A → Prop) (i : Fin 18) :
    (ofCore zero operations equal member).function ⟨i.val,by omega⟩ = operations i := by
  simp only [ofCore,i.isLt,dite_true]

variable (s : Signature A)
abbrev singleton (x : A) := s.function OperationTag.singleton x s.zero
abbrev unordered (x y : A) := s.function OperationTag.unordered x y
abbrev inter (x y : A) := s.function OperationTag.inter x y
abbrev compl (x : A) := s.function OperationTag.compl x s.zero
abbrev liftPair (x : A) := s.function OperationTag.liftPair x s.zero
abbrev liftSecond (x : A) := s.function OperationTag.liftSecond x s.zero
abbrev liftFirst (x : A) := s.function OperationTag.liftFirst x s.zero
abbrev rightCylinder (x : A) := s.function OperationTag.rightCylinder x s.zero
abbrev allSlice (x : A) := s.function OperationTag.allSlice x s.zero
abbrev converse (x : A) := s.function OperationTag.converse x s.zero
abbrev singletonClass := s.function OperationTag.singletonClass s.zero s.zero
abbrev subsetRelation := s.function OperationTag.subsetRelation s.zero s.zero
abbrev differenceWitness (x y : A) := s.function OperationTag.differenceWitness x y
abbrev first (x : A) := s.function OperationTag.first x s.zero
abbrev second (x : A) := s.function OperationTag.second x s.zero
abbrev extract (x : A) := s.function OperationTag.extract x s.zero
abbrev sliceWitness (p x : A) := s.function OperationTag.sliceWitness p x
abbrev subsetWitness (p q : A) := s.function OperationTag.subsetWitness p q
abbrev singletonImage (x : A) := s.function OperationTag.singletonImage x s.zero
abbrev pair (x y : A) := kuratowski s.singleton s.unordered x y
end Signature

structure CoreLaws {A : Type u} (s : Signature A) : Prop where
  e1 : ∀ x, s.equal x x
  e2 : ∀ x y z, s.equal x y ∧ s.equal x z → s.equal y z
  e3 : ∀ x x' y y', s.equal x x' ∧ s.equal y y' ∧ s.member x y → s.member x' y'
  e4a : ∀ x x', s.equal x x' → s.equal (s.singleton x) (s.singleton x')
  e4b : ∀ x x' y y', s.equal x x' ∧ s.equal y y' → s.equal (s.unordered x y) (s.unordered x' y')
  m1 : ∀ x y, (s.member (s.differenceWitness x y) x ↔ s.member (s.differenceWitness x y) y) → s.equal x y
  m2 : ∀ x y, s.member y (s.singleton x) ↔ s.equal y x
  m3 : ∀ x y z, s.member z (s.unordered x y) ↔ s.equal z x ∨ s.equal z y
  m4 : ∀ x y z, s.member z (s.inter x y) ↔ s.member z x ∧ s.member z y
  m5 : ∀ x y, s.member y (s.compl x) ↔ ¬s.member y x
  m6 : ∀ x p q, s.member (s.pair (s.singleton p) (s.singleton q)) (s.liftPair x) ↔ s.member (s.pair p q) x
  m7 : ∀ x p q r, s.member (s.pair (s.singleton (s.singleton p)) (s.pair q r)) (s.liftSecond x) ↔ s.member (s.pair p r) x
  m8 : ∀ x p q r, s.member (s.pair (s.singleton (s.singleton p)) (s.pair q r)) (s.liftFirst x) ↔ s.member (s.pair p q) x
  m9a : ∀ x p, s.member p (s.rightCylinder x) → s.equal p (s.pair (s.first p) (s.second p)) ∧ s.member (s.second p) x
  m9b : ∀ x p q r, s.equal p (s.pair q r) ∧ s.member r x → s.member p (s.rightCylinder x)
  m10a : ∀ x p q, s.member p (s.allSlice x) → s.member (s.pair q (s.singleton p)) x
  m10b : ∀ x p, s.member (s.pair (s.sliceWitness p x) (s.singleton p)) x → s.member p (s.allSlice x)
  m11 : ∀ x p q, s.member (s.pair p q) (s.converse x) ↔ s.member (s.pair q p) x
  m12a : ∀ p, s.member p s.singletonClass → s.equal p (s.singleton (s.extract p))
  m12b : ∀ p q, s.equal p (s.singleton q) → s.member p s.singletonClass
  m13a : ∀ p q r, s.member (s.pair p q) s.subsetRelation ∧ s.member r p → s.member r q
  m13b : ∀ p q, (s.member (s.subsetWitness p q) p → s.member (s.subsetWitness p q) q) → s.member (s.pair p q) s.subsetRelation

namespace CoreLaws
variable {A : Type u} {s : Signature A} (laws : CoreLaws s)
include laws

theorem symmetric {x y : A} (h : s.equal x y) : s.equal y x := laws.e2 x y x ⟨h, laws.e1 x⟩
theorem transitive {x y z : A} (h : s.equal x y) (k : s.equal y z) : s.equal x z :=
  laws.e2 y x z ⟨laws.symmetric h, k⟩

theorem member_congr {x x' y y' : A} (hx : s.equal x x') (hy : s.equal y y') :
    s.member x y ↔ s.member x' y' :=
  ⟨fun h => laws.e3 _ _ _ _ ⟨hx, hy, h⟩,
    fun h => laws.e3 _ _ _ _ ⟨laws.symmetric hx, laws.symmetric hy, h⟩⟩

def setoid : Setoid A := ⟨s.equal, ⟨laws.e1, laws.symmetric, laws.transitive⟩⟩
abbrev Space := Quotient laws.setoid
def inj (x : A) : laws.Space := Quotient.mk laws.setoid x

theorem inj_eq {x y : A} : laws.inj x = laws.inj y ↔ s.equal x y :=
  ⟨Quotient.exact, Quotient.sound (s := laws.setoid)⟩

def membership : laws.Space → laws.Space → Prop :=
  Quotient.lift₂ s.member (fun _ _ _ _ hx hy => propext (laws.member_congr hx hy))

@[simp] theorem membership_inj (x y : A) : laws.membership (laws.inj x) (laws.inj y) ↔ s.member x y := Iff.rfl

def singleton : laws.Space → laws.Space :=
  Quotient.lift (fun x => laws.inj (s.singleton x)) (fun x y h => laws.inj_eq.mpr (laws.e4a x y h))

def unordered : laws.Space → laws.Space → laws.Space :=
  Quotient.lift₂ (fun x y => laws.inj (s.unordered x y))
    (fun x y x' y' hx hy => laws.inj_eq.mpr (laws.e4b x x' y y' ⟨hx, hy⟩))

abbrev pair (x y : laws.Space) : laws.Space := kuratowski laws.singleton laws.unordered x y

@[simp] theorem singleton_inj (x : A) : laws.singleton (laws.inj x) = laws.inj (s.singleton x) := rfl
@[simp] theorem unordered_inj (x y : A) : laws.unordered (laws.inj x) (laws.inj y) = laws.inj (s.unordered x y) := rfl
@[simp] theorem pair_inj (x y : A) : laws.pair (laws.inj x) (laws.inj y) = laws.inj (s.pair x y) := rfl

theorem representative (x : laws.Space) : ∃ y, laws.inj y = x :=
  Quotient.inductionOn x (fun a => ⟨a, rfl⟩)
noncomputable def rep (x : laws.Space) : A := (laws.representative x).choose
theorem rep_eq (x : laws.Space) : laws.inj (laws.rep x) = x := (laws.representative x).choose_spec

theorem membership_rep (x y : laws.Space) : s.member (laws.rep x) (laws.rep y) ↔ laws.membership x y := by
  change laws.membership (laws.inj (laws.rep x)) (laws.inj (laws.rep y)) ↔ _
  rw [laws.rep_eq, laws.rep_eq]

theorem membership_rep_left (x : laws.Space) (y : A) :
    s.member (laws.rep x) y ↔ laws.membership x (laws.inj y) := by
  change laws.membership (laws.inj (laws.rep x)) (laws.inj y) ↔ _
  rw [laws.rep_eq]

theorem membership_rep_right (x : A) (y : laws.Space) :
    s.member x (laws.rep y) ↔ laws.membership (laws.inj x) y := by
  change laws.membership (laws.inj x) (laws.inj (laws.rep y)) ↔ _
  rw [laws.rep_eq]

theorem extensional : OpenTuring.Logic.FirstOrder.Internal.Extensional laws.membership := by
  intro x y same
  apply Quotient.inductionOn₂ x y (motive := fun x y =>
    (∀ p, laws.membership p x ↔ laws.membership p y) → x = y) ?_ same
  intro a b h
  exact laws.inj_eq.mpr (laws.m1 a b (h (laws.inj (s.differenceWitness a b))))

theorem mem_singleton (x y : laws.Space) : laws.membership y (laws.singleton x) ↔ y = x :=
  Quotient.inductionOn₂ x y (fun a b => (laws.m2 a b).trans laws.inj_eq.symm)

theorem mem_unordered (x y z : laws.Space) :
    laws.membership z (laws.unordered x y) ↔ z = x ∨ z = y :=
  Quotient.inductionOn₃ x y z (fun a b c => (laws.m3 a b c).trans (or_congr laws.inj_eq.symm laws.inj_eq.symm))

noncomputable def selectedUnary (f : A → A) (x : laws.Space) : laws.Space := laws.inj (f (laws.rep x))
noncomputable def selectedBinary (f : A → A → A) (x y : laws.Space) : laws.Space := laws.inj (f (laws.rep x) (laws.rep y))

theorem mem_inter (x y z : laws.Space) :
    laws.membership z (laws.selectedBinary s.inter x y) ↔ laws.membership z x ∧ laws.membership z y := by
  change laws.membership z (laws.inj _) ↔ _
  rw [← laws.membership_rep_left]
  exact (laws.m4 _ _ _).trans (and_congr (laws.membership_rep z x) (laws.membership_rep z y))

theorem mem_compl (x y : laws.Space) :
    laws.membership y (laws.selectedUnary s.compl x) ↔ ¬laws.membership y x := by
  change laws.membership y (laws.inj _) ↔ _
  rw [← laws.membership_rep_left]
  exact (laws.m5 _ _).trans (not_congr (laws.membership_rep y x))

theorem mem_liftPair (x p q : laws.Space) :
    laws.membership (laws.pair (laws.singleton p) (laws.singleton q)) (laws.selectedUnary s.liftPair x) ↔
      laws.membership (laws.pair p q) x := by
  obtain ⟨a, rfl⟩ := laws.representative p
  obtain ⟨b, rfl⟩ := laws.representative q
  exact (laws.m6 _ a b).trans (laws.membership_rep_right _ x)

theorem mem_liftSecond (x p q r : laws.Space) :
    laws.membership (laws.pair (laws.singleton (laws.singleton p)) (laws.pair q r)) (laws.selectedUnary s.liftSecond x) ↔
      laws.membership (laws.pair p r) x := by
  obtain ⟨a, rfl⟩ := laws.representative p
  obtain ⟨b, rfl⟩ := laws.representative q
  obtain ⟨c, rfl⟩ := laws.representative r
  exact (laws.m7 _ a b c).trans (laws.membership_rep_right _ x)

theorem mem_liftFirst (x p q r : laws.Space) :
    laws.membership (laws.pair (laws.singleton (laws.singleton p)) (laws.pair q r)) (laws.selectedUnary s.liftFirst x) ↔
      laws.membership (laws.pair p q) x := by
  obtain ⟨a, rfl⟩ := laws.representative p
  obtain ⟨b, rfl⟩ := laws.representative q
  obtain ⟨c, rfl⟩ := laws.representative r
  exact (laws.m8 _ a b c).trans (laws.membership_rep_right _ x)

theorem mem_rightCylinder (x p : laws.Space) :
    laws.membership p (laws.selectedUnary s.rightCylinder x) ↔
      ∃ q r, p = laws.pair q r ∧ laws.membership r x := by
  obtain ⟨a, rfl⟩ := laws.representative p
  constructor
  · intro h
    obtain ⟨shape, member⟩ := laws.m9a (laws.rep x) a h
    exact ⟨laws.inj (s.first a), laws.inj (s.second a), laws.inj_eq.mpr shape,
      (laws.membership_rep_right _ x).mp member⟩
  · rintro ⟨q, r, shape, member⟩
    obtain ⟨b, rfl⟩ := laws.representative q
    obtain ⟨c, rfl⟩ := laws.representative r
    exact laws.m9b _ a b c ⟨laws.inj_eq.mp shape, (laws.membership_rep_right _ x).mpr member⟩

theorem mem_allSlice (x p : laws.Space) :
    laws.membership p (laws.selectedUnary s.allSlice x) ↔
      ∀ q, laws.membership (laws.pair q (laws.singleton p)) x := by
  obtain ⟨a, rfl⟩ := laws.representative p
  constructor
  · intro h q
    obtain ⟨b, rfl⟩ := laws.representative q
    exact (laws.membership_rep_right _ x).mp (laws.m10a _ a b h)
  · intro h
    exact laws.m10b _ a ((laws.membership_rep_right _ x).mpr (h (laws.inj (s.sliceWitness a (laws.rep x)))))

theorem mem_converse (x p q : laws.Space) :
    laws.membership (laws.pair p q) (laws.selectedUnary s.converse x) ↔
      laws.membership (laws.pair q p) x := by
  obtain ⟨a, rfl⟩ := laws.representative p
  obtain ⟨b, rfl⟩ := laws.representative q
  exact (laws.m11 _ a b).trans (laws.membership_rep_right _ x)

theorem mem_singletonClass (p : laws.Space) :
    laws.membership p (laws.inj s.singletonClass) ↔ ∃ q, p = laws.singleton q := by
  obtain ⟨a, rfl⟩ := laws.representative p
  constructor
  · intro h
    exact ⟨laws.inj (s.extract a), laws.inj_eq.mpr (laws.m12a a h)⟩
  · rintro ⟨q, h⟩
    obtain ⟨b, rfl⟩ := laws.representative q
    exact laws.m12b a b (laws.inj_eq.mp h)

theorem mem_subsetRelation (p q : laws.Space) :
    laws.membership (laws.pair p q) (laws.inj s.subsetRelation) ↔
      ∀ r, laws.membership r p → laws.membership r q := by
  obtain ⟨a, rfl⟩ := laws.representative p
  obtain ⟨b, rfl⟩ := laws.representative q
  constructor
  · intro h r
    obtain ⟨c, rfl⟩ := laws.representative r
    exact fun h' => laws.m13a a b c ⟨h, h'⟩
  · intro h
    exact laws.m13b a b (h (laws.inj (s.subsetWitness a b)))

/-- Every finite-core model produces all thirteen finite operation laws.
The witness functions other than singleton and pairing are deliberately
selected from representatives, without asserting their congruence. -/
noncomputable def finiteBasis : FiniteBasis laws.membership where
  nonempty := ⟨laws.inj s.zero⟩
  extensional := laws.extensional
  singleton := laws.singleton
  unordered := laws.unordered
  inter := laws.selectedBinary s.inter
  compl := laws.selectedUnary s.compl
  liftPair := laws.selectedUnary s.liftPair
  liftSecond := laws.selectedUnary s.liftSecond
  liftFirst := laws.selectedUnary s.liftFirst
  rightCylinder := laws.selectedUnary s.rightCylinder
  allSlice := laws.selectedUnary s.allSlice
  converse := laws.selectedUnary s.converse
  singletonClass := laws.inj s.singletonClass
  subsetRelation := laws.inj s.subsetRelation
  mem_singleton := laws.mem_singleton
  mem_unordered := laws.mem_unordered
  mem_inter := laws.mem_inter
  mem_compl := laws.mem_compl
  mem_liftPair := laws.mem_liftPair
  mem_liftSecond := laws.mem_liftSecond
  mem_liftFirst := laws.mem_liftFirst
  mem_rightCylinder := laws.mem_rightCylinder
  mem_allSlice := laws.mem_allSlice
  mem_converse := laws.mem_converse
  mem_singletonClass := laws.mem_singletonClass
  mem_subsetRelation := laws.mem_subsetRelation

end CoreLaws
end OpenTuring.Theory.NF.FiniteAxioms
