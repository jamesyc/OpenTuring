module
public import OpenTuring.Theory.NF.FiniteAxioms.Core
public import OpenTuring.Theory.NF.FiniteBasis.Relations

/-! The exact operation facts available before selecting representatives.
Intersection, complement, cylinders and slices are extensional operations.
The three lifts and converse are used only on the shapes specified by the
finite clauses; no global congruence for those partial specifications is
asserted. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.CoreLaws
variable {A : Type u} {s : Signature A} (laws : CoreLaws s)

theorem inj_inter (x y : A) : laws.inj (s.inter x y) =
    laws.finiteBasis.inter (laws.inj x) (laws.inj y) := by
  apply laws.extensional
  intro p
  obtain ⟨a,rfl⟩ := laws.representative p
  rw [laws.finiteBasis.mem_inter]
  exact laws.m4 x y a

theorem inj_compl (x : A) : laws.inj (s.compl x) = laws.finiteBasis.compl (laws.inj x) := by
  apply laws.extensional
  intro p
  obtain ⟨a,rfl⟩ := laws.representative p
  rw [laws.finiteBasis.mem_compl]
  exact laws.m5 x a

theorem inj_rightCylinder (x : A) : laws.inj (s.rightCylinder x) =
    laws.finiteBasis.rightCylinder (laws.inj x) := by
  apply laws.extensional
  intro p
  obtain ⟨a,rfl⟩ := laws.representative p
  rw [laws.finiteBasis.mem_rightCylinder]
  constructor
  · intro h
    obtain ⟨shape,member⟩ := laws.m9a x a h
    exact ⟨laws.inj (s.first a),laws.inj (s.second a),laws.inj_eq.mpr shape,member⟩
  · rintro ⟨q,r,shape,member⟩
    obtain ⟨b,rfl⟩ := laws.representative q
    obtain ⟨c,rfl⟩ := laws.representative r
    exact laws.m9b x a b c ⟨laws.inj_eq.mp shape,member⟩

theorem inj_allSlice (x : A) : laws.inj (s.allSlice x) = laws.finiteBasis.allSlice (laws.inj x) := by
  apply laws.extensional
  intro p
  obtain ⟨a,rfl⟩ := laws.representative p
  rw [laws.finiteBasis.mem_allSlice]
  constructor
  · intro h q
    obtain ⟨b,rfl⟩ := laws.representative q
    exact laws.m10a x a b h
  · intro h
    exact laws.m10b x a (h (laws.inj (s.sliceWitness a x)))

theorem raw_liftPair (x : A) (p q : laws.Space) :
    laws.membership (laws.finiteBasis.pair (laws.finiteBasis.singleton p) (laws.finiteBasis.singleton q))
        (laws.inj (s.liftPair x)) ↔
      laws.membership (laws.finiteBasis.pair p q) (laws.inj x) := by
  obtain ⟨a,rfl⟩ := laws.representative p
  obtain ⟨b,rfl⟩ := laws.representative q
  exact laws.m6 x a b

theorem raw_liftSecond (x : A) (p q r : laws.Space) :
    laws.membership (laws.finiteBasis.pair (laws.finiteBasis.singleton (laws.finiteBasis.singleton p))
      (laws.finiteBasis.pair q r)) (laws.inj (s.liftSecond x)) ↔
      laws.membership (laws.finiteBasis.pair p r) (laws.inj x) := by
  obtain ⟨a,rfl⟩ := laws.representative p
  obtain ⟨b,rfl⟩ := laws.representative q
  obtain ⟨c,rfl⟩ := laws.representative r
  exact laws.m7 x a b c

theorem raw_liftFirst (x : A) (p q r : laws.Space) :
    laws.membership (laws.finiteBasis.pair (laws.finiteBasis.singleton (laws.finiteBasis.singleton p))
      (laws.finiteBasis.pair q r)) (laws.inj (s.liftFirst x)) ↔
      laws.membership (laws.finiteBasis.pair p q) (laws.inj x) := by
  obtain ⟨a,rfl⟩ := laws.representative p
  obtain ⟨b,rfl⟩ := laws.representative q
  obtain ⟨c,rfl⟩ := laws.representative r
  exact laws.m8 x a b c

theorem raw_converse (x : A) (p q : laws.Space) :
    laws.membership (laws.finiteBasis.pair p q) (laws.inj (s.converse x)) ↔
      laws.membership (laws.finiteBasis.pair q p) (laws.inj x) := by
  obtain ⟨a,rfl⟩ := laws.representative p
  obtain ⟨b,rfl⟩ := laws.representative q
  exact laws.m11 x a b

theorem inter_eq_of_guard (x y guard : laws.Space)
    (same : ∀ p, laws.membership p guard → (laws.membership p x ↔ laws.membership p y)) :
    laws.finiteBasis.inter x guard = laws.finiteBasis.inter y guard := by
  apply laws.extensional
  intro p
  rw [laws.finiteBasis.mem_inter,laws.finiteBasis.mem_inter]
  exact ⟨fun ⟨member,within⟩ => ⟨(same p within).mp member,within⟩,
    fun ⟨member,within⟩ => ⟨(same p within).mpr member,within⟩⟩

end OpenTuring.Theory.NF.FiniteAxioms.CoreLaws
