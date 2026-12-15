module
public import OpenTuring.SetTheory.Order.DefinableInduction
public import OpenTuring.SetTheory.Order.GlobalSelection
public import OpenTuring.SetTheory.Order.FiniteSetBridge
public import OpenTuring.SetTheory.Order.FiniteUnions

/-! Finite closure under internally finite parent dependencies.  The
vertex order is used only through first-order induction, and every
selected family and union is represented in the host. -/
@[expose] public section

namespace OpenTuring.SetTheory.Hulls

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure FiniteParentSystem (order : DefinableGlobalWellOrder V) where
  carrier : V
  vertex : V → V
  vertex_defined : ℒₛₑₜ-function₁[V] vertex
  children : V → V
  children_defined : ℒₛₑₜ-function₁[V] children
  children_inside : ∀ t ∈ carrier, children t ⊆ carrier
  children_finite : ∀ t ∈ carrier, InternallyFinite (children t)
  children_earlier : ∀ t ∈ carrier, ∀ child ∈ children t,
    order.relation (vertex child) (vertex t)

namespace FiniteParentSystem

variable {order : DefinableGlobalWellOrder V} (system : FiniteParentSystem order)

def Closed (Q : V) : Prop := Q ⊆ system.carrier ∧ ∀ t ∈ Q, system.children t ⊆ Q

theorem closed_defined : ℒₛₑₜ-predicate[V] system.Closed := by
  let childDef := system.children_defined
  unfold Closed
  definability

def Container (seed Q : V) : Prop := InternallyFinite Q ∧ system.Closed Q ∧ seed ⊆ Q

theorem container_defined : ℒₛₑₜ-relation[V] system.Container := by
  let finiteDef := internallyFinite_defined (V := V)
  let closedDef := system.closed_defined
  unfold Container
  definability

theorem closed_union {family : V} (all : ∀ Q ∈ family, system.Closed Q) : system.Closed (⋃ˢ family) := by
  constructor
  · intro t member
    obtain ⟨Q, qIn, tIn⟩ := mem_sUnion_iff.mp member
    exact (all Q qIn).1 t tIn
  · intro t member child childIn
    obtain ⟨Q, qIn, tIn⟩ := mem_sUnion_iff.mp member
    exact mem_sUnion_iff.mpr ⟨Q, qIn, (all Q qIn).2 t tIn child childIn⟩

theorem closed_insert {Q t : V} (closed : system.Closed Q) (inside : t ∈ system.carrier)
    (children : system.children t ⊆ Q) : system.Closed (insert t Q) := by
  constructor
  · intro x member
    exact (mem_insert.mp member).elim (fun same => same.symm ▸ inside) (closed.1 x)
  · intro x member child childIn
    apply mem_insert.mpr
    apply Or.inr
    rcases mem_insert.mp member with same | old
    · exact children child (same ▸ childIn)
    · exact closed.2 x old child childIn

theorem closed_inter {Q R : V} (first : system.Closed Q) (second : system.Closed R) :
    system.Closed (Q ∩ R) := by
  constructor
  · exact fun x member => first.1 x (mem_inter_iff.mp member).1
  · intro t member child childIn
    obtain ⟨inQ, inR⟩ := mem_inter_iff.mp member
    exact mem_inter_iff.mpr ⟨first.2 t inQ child childIn, second.2 t inR child childIn⟩

theorem container_of_pointwise {seed : V} (finite : InternallyFinite seed)
    (each : ∀ t ∈ seed, ∃ Q, InternallyFinite Q ∧ system.Closed Q ∧ t ∈ Q) :
    ∃ Q, system.Container seed Q := by
  let R (t Q : V) := InternallyFinite Q ∧ system.Closed Q ∧ t ∈ Q
  have rDefined : ℒₛₑₜ-relation[V] R := by
    let finiteDef := internallyFinite_defined (V := V)
    let closedDef := system.closed_defined
    unfold R
    definability
  let choose := order.select R rDefined
  have chooseDefined : ℒₛₑₜ-function₁[V] choose := order.select_defined rDefined
  have selected (t : V) (member : t ∈ seed) : R t (choose t) := order.select_spec rDefined t (each t member)
  let family := repl choose chooseDefined seed
  have finiteFamily : InternallyFinite family := finite.image choose chooseDefined
  have memberSpec (Q : V) (member : Q ∈ family) : InternallyFinite Q ∧ system.Closed Q := by
    obtain ⟨t, tIn, rfl⟩ := (repl_spec chooseDefined).mp member
    exact ⟨(selected t tIn).1, (selected t tIn).2.1⟩
  refine ⟨⋃ˢ family, finiteFamily.sUnion (fun Q member => (memberSpec Q member).1),
    system.closed_union (fun Q member => (memberSpec Q member).2), ?_⟩
  intro t tIn
  exact mem_sUnion_iff.mpr ⟨choose t, (repl_spec chooseDefined).mpr ⟨t, tIn, rfl⟩,
    (selected t tIn).2.2⟩

theorem point_container {t : V} (inside : t ∈ system.carrier) :
    ∃ Q, InternallyFinite Q ∧ system.Closed Q ∧ t ∈ Q := by
  let P (v : V) := ∀ t ∈ system.carrier, system.vertex t = v →
    ∃ Q, InternallyFinite Q ∧ system.Closed Q ∧ t ∈ Q
  have defined : ℒₛₑₜ-predicate[V] P := by
    let vertexDef := system.vertex_defined
    let finiteDef := internallyFinite_defined (V := V)
    let closedDef := system.closed_defined
    unfold P
    definability
  have all : ∀ v, P v := by
    apply order.induction defined
    intro v previous t tIn reads
    obtain ⟨Q, finite, closed, children⟩ := system.container_of_pointwise (system.children_finite t tIn)
      (fun child member => previous (system.vertex child)
        (reads ▸ system.children_earlier t tIn child member) child
          (system.children_inside t tIn child member) rfl)
    exact ⟨insert t Q, finite.insert t, system.closed_insert closed tIn children,
      mem_insert.mpr (.inl rfl)⟩
  exact all (system.vertex t) t inside rfl

theorem container_exists {seed : V} (finite : InternallyFinite seed) (inside : seed ⊆ system.carrier) :
    ∃ Q, system.Container seed Q :=
  system.container_of_pointwise finite (fun t member => system.point_container (inside t member))

noncomputable def leastWithin (seed bound : V) : V :=
  sep bound (fun x => ∀ Q, Q ⊆ bound → system.Closed Q → seed ⊆ Q → x ∈ Q)
    (by let closedDef := system.closed_defined; definability)

theorem mem_leastWithin (seed bound x : V) : x ∈ system.leastWithin seed bound ↔
    x ∈ bound ∧ ∀ Q, Q ⊆ bound → system.Closed Q → seed ⊆ Q → x ∈ Q := mem_sep_iff

theorem leastWithin_spec {seed bound : V} (container : system.Container seed bound) :
    system.Container seed (system.leastWithin seed bound) ∧
      ∀ Q, system.Closed Q → seed ⊆ Q → system.leastWithin seed bound ⊆ Q := by
  have inBound : system.leastWithin seed bound ⊆ bound :=
    fun x member => ((system.mem_leastWithin seed bound x).mp member).1
  have contains : seed ⊆ system.leastWithin seed bound := by
    intro x member
    exact (system.mem_leastWithin seed bound x).mpr
      ⟨container.2.2 x member, fun _ _ _ includes => includes x member⟩
  have closed : system.Closed (system.leastWithin seed bound) := by
    constructor
    · exact subset_trans inBound container.2.1.1
    · intro t member child childIn
      obtain ⟨tIn, universal⟩ := (system.mem_leastWithin seed bound t).mp member
      exact (system.mem_leastWithin seed bound child).mpr
        ⟨container.2.1.2 t tIn child childIn,
          fun Q included qClosed seeds => qClosed.2 t (universal Q included qClosed seeds) child childIn⟩
  refine ⟨⟨container.1.mono inBound, closed, contains⟩, ?_⟩
  intro Q qClosed includes x member
  have inIntersection := ((system.mem_leastWithin seed bound x).mp member).2 (Q ∩ bound)
    (fun _ hit => (mem_inter_iff.mp hit).2) (system.closed_inter qClosed container.2.1)
    (fun y yIn => mem_inter_iff.mpr ⟨includes y yIn, container.2.2 y yIn⟩)
  exact (mem_inter_iff.mp inIntersection).1

theorem leastWithin_defined : ℒₛₑₜ-function₂[V] system.leastWithin := by
  let closedDef := system.closed_defined
  let R (out seed bound : V) := ∀ x, x ∈ out ↔ x ∈ bound ∧
    ∀ Q, Q ⊆ bound → system.Closed Q → seed ⊆ Q → x ∈ Q
  have defined : ℒₛₑₜ-relation₃[V] R := by unfold R; definability
  exact defined.of_iff fun v => by
    change v 0 = system.leastWithin (v 1) (v 2) ↔ R (v 0) (v 1) (v 2)
    unfold R
    rw [mem_ext_iff]
    constructor
    · exact fun reads x => (reads x).trans (system.mem_leastWithin (v 1) (v 2) x)
    · exact fun reads x => (reads x).trans (system.mem_leastWithin (v 1) (v 2) x).symm

noncomputable def closure (seed : V) : V :=
  system.leastWithin seed (order.select system.Container system.container_defined seed)

theorem closure_defined : ℒₛₑₜ-function₁[V] system.closure := by
  let withinDef := system.leastWithin_defined
  let selectDef := order.select_defined system.container_defined
  unfold closure
  definability

theorem closure_spec {seed : V} (finite : InternallyFinite seed) (inside : seed ⊆ system.carrier) :
    system.Container seed (system.closure seed) ∧
      ∀ Q, system.Closed Q → seed ⊆ Q → system.closure seed ⊆ Q :=
  system.leastWithin_spec (order.select_spec system.container_defined seed
    (system.container_exists finite inside))

theorem closure_fixed {seed : V} (finite : InternallyFinite seed) (closed : system.Closed seed) :
    system.closure seed = seed := by
  have spec := system.closure_spec finite closed.1
  exact SetTheory.subset_antisymm (spec.2 seed closed (subset_refl _)) spec.1.2.2

theorem closure_idempotent {seed : V} (finite : InternallyFinite seed) (inside : seed ⊆ system.carrier) :
    system.closure (system.closure seed) = system.closure seed :=
  system.closure_fixed (system.closure_spec finite inside).1.1 (system.closure_spec finite inside).1.2.1

theorem closure_mono {first second : V} (finite : InternallyFinite second)
    (inside : second ⊆ system.carrier) (included : first ⊆ second) :
    system.closure first ⊆ system.closure second := by
  have target := (system.closure_spec finite inside).1
  exact (system.closure_spec (finite.mono included) (subset_trans included inside)).2
    _ target.2.1 (subset_trans included target.2.2)

/-- A first-order invariant preserved by dependencies propagates from
the seed to its least finite closure. -/
theorem closure_preserves {seed : V} (finite : InternallyFinite seed) (inside : seed ⊆ system.carrier)
    (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) (initial : ∀ t ∈ seed, P t)
    (preserved : ∀ t ∈ system.carrier, P t → ∀ child ∈ system.children t, P child) :
    ∀ t ∈ system.closure seed, P t := by
  let invariant := sep system.carrier P defined
  have closed : system.Closed invariant := by
    constructor
    · exact fun _ member => (mem_sep_iff.mp member).1
    · intro t member child childIn
      obtain ⟨tIn, holds⟩ := mem_sep_iff.mp member
      exact mem_sep_iff.mpr ⟨system.children_inside t tIn child childIn,
        preserved t tIn holds child childIn⟩
  have contained := (system.closure_spec finite inside).2 invariant closed
    (fun t member => mem_sep_iff.mpr ⟨inside t member, initial t member⟩)
  exact fun t member => (mem_sep_iff.mp (contained t member)).2

end FiniteParentSystem
end OpenTuring.SetTheory.Hulls
