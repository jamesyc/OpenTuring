module
public import OpenTuring.SetTheory.Membership.Relations


/-! Set operations and schemas for a membership relation. The caller chooses
which binary predicates, with parameters, are admitted in each schema. -/
@[expose] public section

namespace OpenTuring.SetTheory.Membership

open OpenTuring.Logic.FirstOrder

variable {V : Type u} {E : V → V → Prop}

def Subset (E : V → V → Prop) (a b : V) : Prop := ∀ x, E x a → E x b

/-- Pairing and Union can be used independently, including in fragments weaker than ZF. -/
abbrev Pairing (E : V → V → Prop) := ∀ a b, ∃ p, OpenTuring.SetTheory.Arithmetic.Pair E a b p
abbrev Unions (E : V → V → Prop) := ∀ a, ∃ u, ∀ x, E x u ↔ ∃ y, E y a ∧ E x y

noncomputable def Pairing.pair (pairs : Pairing E) (a b : V) : V := (pairs a b).choose
theorem Pairing.mem_pair (pairs : Pairing E) (a b x : V) :
    E x (pairs.pair a b) ↔ x = a ∨ x = b := (pairs a b).choose_spec x

noncomputable def Unions.union (unions : Unions E) (a : V) : V := (unions a).choose
theorem Unions.mem_union (unions : Unions E) (a x : V) :
    E x (unions.union a) ↔ ∃ y, E y a ∧ E x y := (unions a).choose_spec x

structure Operations (E : V → V → Prop) : Prop where
  extensional : Internal.Extensional E
  emptySet : ∃ p, OpenTuring.SetTheory.Arithmetic.Empty E p
  pairs : Pairing E
  powerSet : ∀ a, ∃ p, ∀ x, E x p ↔ Subset E x a
  unionSet : Unions E


/-- Inhabitedness follows from the empty-set capability. -/
theorem Operations.inhabited (operations : Operations E) : Nonempty V :=
  let ⟨point, _⟩ := operations.emptySet
  ⟨point⟩

def NonemptySet (E : V → V → Prop) (a : V) : Prop := ∃ x, E x a

def Transitive (E : V → V → Prop) (a : V) : Prop := ∀ x, E x a → Subset E x a

theorem Subset.refl (a : V) : Subset E a a := fun _ h => h

theorem Subset.trans {a b c : V} (ab : Subset E a b) (bc : Subset E b c) : Subset E a c :=
  fun x hx => bc x (ab x hx)

theorem Subset.antisymm (extensional : Internal.Extensional E) {a b : V}
    (ab : Subset E a b) (ba : Subset E b a) : a = b :=
  extensional a b (fun x => ⟨ab x, ba x⟩)

/-- Least among members of an internal set, without any model existence axiom. -/
def Least (E r : V → V → Prop) (a x : V) : Prop :=
  E x a ∧ ∀ y, E y a → x = y ∨ r x y

/-- A well-order of an internal set: the minimum condition ranges over
the subsets which are themselves elements of the model. -/
structure WellOrderOn (E r : V → V → Prop) (a : V) : Prop where
  irrefl : ∀ x, E x a → ¬r x x
  trans : ∀ x y z, E x a → E y a → E z a → r x y → r y z → r x z
  compare : ∀ x y, E x a → E y a → r x y ∨ x = y ∨ r y x
  least : ∀ b, Subset E b a → (∃ x, E x b) → ∃ x, E x b ∧ ∀ y, E y b → x = y ∨ r x y


theorem WellOrderOn.restrict {r : V → V → Prop} {a b : V}
    (order : WellOrderOn E r a) (included : Subset E b a) : WellOrderOn E r b where
  irrefl x hx := order.irrefl x (included x hx)
  trans x y z hx hy hz := order.trans x y z (included x hx) (included y hy) (included z hz)
  compare x y hx hy := order.compare x y (included x hx) (included y hy)
  least c hc := order.least c (hc.trans included)

theorem WellOrderOn.asymm {r : V → V → Prop} {a x y : V} (order : WellOrderOn E r a)
    (hx : E x a) (hy : E y a) (hxy : r x y) (hyx : r y x) : False :=
  order.irrefl x hx (order.trans x y x hx hy hx hxy hyx)

/-- Minimal elements are required only for nonempty internal subsets of the domain.
Set Foundation supplies this everywhere. An internally well-ordered ordinal suffices too. -/
def HasMinima (E : V → V → Prop) (domain : V) : Prop :=
  ∀ bad, Subset E bad domain → (∃ i, E i bad) →
    ∃ i, E i bad ∧ ∀ j, E j i → ¬E j bad

theorem WellOrderOn.congr {a : V} {r s : V → V → Prop}
    (h : WellOrderOn E r a) (same : ∀ x y, E x a → E y a → (r x y ↔ s x y)) :
    WellOrderOn E s a where
  irrefl x hx hs := h.irrefl x hx ((same x x hx hx).mpr hs)
  trans x y z hx hy hz first next :=
    (same x z hx hz).mp (h.trans x y z hx hy hz ((same x y hx hy).mpr first) ((same y z hy hz).mpr next))
  compare x y hx hy := (or_congr (same x y hx hy) (or_congr Iff.rfl (same y x hy hx))).mp (h.compare x y hx hy)
  least b subset some := by
    obtain ⟨x,hx,least⟩ := h.least b subset some
    exact ⟨x,hx,fun y hy => (or_congr Iff.rfl (same x y (subset x hx) (subset y hy))).mp (least y hy)⟩

def ChoiceFunctions (E : V → V → Prop) : Prop :=
  ∀ family, (∀ a, E a family → ∃ x, E x a) →
    ∃ f, OpenTuring.SetTheory.Arithmetic.FunctionOn E f family ∧ ∀ x y, E x family → OpenTuring.SetTheory.Arithmetic.At E f x y → E y x

abbrev Separation (E : V → V → Prop) (admitted : (V → V → Prop) → Prop) : Prop :=
  ∀ r, admitted r → ∀ source anchor, ∃ output, ∀ x, E x output ↔ E x source ∧ r x anchor

abbrev Replacement (E : V → V → Prop) (admitted : (V → V → Prop) → Prop) : Prop :=
  ∀ r, admitted r → (∀ x y z, r x y → r x z → y = z) → ∀ source,
    ∃ output, ∀ y, E y output ↔ ∃ x, E x source ∧ r x y


/-- Domain-local Replacement is available whenever the chosen predicate family
is closed under restricting its first argument to an internal domain. -/
theorem Replacement.onDomain {admitted : (V → V → Prop) → Prop}
    (replacement : Replacement E admitted)
    (restrictDomain : ∀ d r, admitted r → admitted (fun x y => E x d ∧ r x y))
    {r : V → V → Prop} (defined : admitted r) (domain : V)
    (unique : ∀ x, E x domain → ∀ y z, r x y → r x z → y = z) :
    ∃ output, ∀ y, E y output ↔ ∃ x, E x domain ∧ r x y := by
  obtain ⟨output, meaning⟩ := replacement _ (restrictDomain domain r defined)
    (fun x y z hy hz => unique x hy.1 y z hy.2 hz.2) domain
  refine ⟨output, fun y => (meaning y).trans ?_⟩
  exact exists_congr fun x => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h⟩⟩

structure Schemas (E : V → V → Prop) (admitted : (V → V → Prop) → Prop)
    (replacementLanguage : (V → V → Prop) → Prop := admitted) : Prop where
  separation : Separation E admitted
  replacement : Replacement E replacementLanguage

/-- Restrict Separation and Replacement independently. Neither inclusion changes
the language admitted by the other schema. -/
theorem Schemas.restrict {S R S' R' : (V → V → Prop) → Prop} (schemas : Schemas E S R)
    (separationIncluded : ∀ r, S' r → S r)
    (replacementIncluded : ∀ r, R' r → R r) : Schemas E S' R' :=
  ⟨fun r h => schemas.separation r (separationIncluded r h),
    fun r h => schemas.replacement r (replacementIncluded r h)⟩

/-- A base theory and the schemas it supports in a specified language.
Interpreting a new symbol on the domain does not change either field. -/
structure ModelWithSchemas (base : Prop) (E : V → V → Prop)
    (admitted : (V → V → Prop) → Prop) (replacementLanguage : (V → V → Prop) → Prop := admitted) : Prop where
  ordinary : base
  schemas : Schemas E admitted replacementLanguage

/-- Change the base proposition without changing either schema language. -/
theorem ModelWithSchemas.mapBase {base target : Prop}
    {S R : (V → V → Prop) → Prop} (model : ModelWithSchemas base E S R)
    (map : base → target) : ModelWithSchemas target E S R :=
  ⟨map model.ordinary, model.schemas⟩

/-- Restrict either schema language while preserving the supplied base. -/
theorem ModelWithSchemas.restrict {base : Prop} {S R S' R' : (V → V → Prop) → Prop}
    (model : ModelWithSchemas base E S R)
    (separationIncluded : ∀ r, S' r → S r)
    (replacementIncluded : ∀ r, R' r → R r) : ModelWithSchemas base E S' R' :=
  ⟨model.ordinary, model.schemas.restrict separationIncluded replacementIncluded⟩

end OpenTuring.SetTheory.Membership
