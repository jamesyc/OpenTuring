module
public import OpenTuring.Theory.NFU.GraphRaising

/-! Represented collections of graph types, their stability, and gluing.
Fixedness is a semantic class predicate, deliberately not claimed to be a
stratified unary predicate. The image/preimage constructions keep the two
ambient type levels separate. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def GraphFixed (x : V) : Prop := model.IsGraphType x ∧ model.graphRaise x = x

def GraphStable (source : V) : Prop :=
  ∀y, E y source ↔ ∃x, E x source ∧ model.graphRaise x = y

def GraphTransitive (source : V) : Prop :=
  ∀x, E x source → ∀y, model.GraphMembership y x → E y source

theorem graphTransitive_defined {n : Nat} (types : Fin n → Int) (source : Fin n) :
    Definable E types (fun args => model.GraphTransitive (args source)) := by
  let level := types source - 1
  let inner : Fin (n+2) → Int := Fin.cases level (Fin.cases level types)
  let x : Fin (n+2) := (0 : Fin (n+1)).succ
  have inside : Definable E inner (fun args => E (args x) (args source.succ.succ)) :=
    Definable.mem x source.succ.succ (by change (types source - 1) + 1 = types source; omega)
  have predecessor : Definable E inner (fun args => model.GraphMembership (args 0) (args x)) :=
    model.graphMembership_defined 0 x rfl
  have conclusion : Definable E inner (fun args => E (args 0) (args source.succ.succ)) :=
    Definable.mem 0 source.succ.succ (by change (types source - 1) + 1 = types source; omega)
  apply (inside.imp (predecessor.imp conclusion)).all_first.all_first.congr
  intro args
  change (∀x y, E x (args source) → model.GraphMembership y x → E y (args source)) ↔
    (∀x, E x (args source) → ∀y, model.GraphMembership y x → E y (args source))
  exact ⟨fun h x hx y => h x y hx,fun h x y hx => h x hx y⟩

theorem graphStable_image {source x : V} (stable : model.GraphStable source) (member : E x source) :
    E (model.graphRaise x) source := (stable _).mpr ⟨x,member,rfl⟩

theorem graphStable_preimage {source y : V} (stable : model.GraphStable source) (member : E y source) :
    ∃x, E x source ∧ model.graphRaise x = y := (stable y).mp member

theorem graphStable_of_fixed {source : V} (fixed : ∀x, E x source → model.GraphFixed x) :
    model.GraphStable source := by
  intro y
  constructor
  · intro member
    exact ⟨y,member,(fixed y member).2⟩
  · rintro ⟨x,member,same⟩
    have equal : x = y := (fixed x member).2.symm.trans same
    exact equal ▸ member

theorem graphRaise_image_exists (source : V) :
    ∃image, S image ∧ ∀y, E y image ↔ ∃x, E x source ∧ model.graphRaise x = y := by
  let types : Fin 2 → Int := Fin.cases (-6) (fun _ => 0)
  have inside : Definable E types (fun args => E (args 0) source) := Definable.mem_parameter 0 source
  have raised : Definable E types (fun args => model.graphRaise (args 0) = args 1) :=
    model.graphRaise_defined 0 1 (by decide)
  exact model.set_exists (P := fun y => ∃x, E x source ∧ model.graphRaise x = y)
    (inside.and raised).ex_first

theorem graphRaise_preimage_exists (source : V) :
    ∃preimage, S preimage ∧ ∀x, E x preimage ↔ model.IsGraphType x ∧ E (model.graphRaise x) source := by
  let types : Fin 2 → Int := Fin.cases 6 (fun _ => 0)
  have raised : Definable E types (fun args => model.graphRaise (args 1) = args 0) :=
    model.graphRaise_defined 1 0 rfl
  have inside : Definable E types (fun args => E (args 0) source) := Definable.mem_parameter 0 source
  have member : Definable E (fun _ : Fin 1 => 0) (fun args => E (model.graphRaise (args 0)) source) :=
    raised.substitute (f := fun args => model.graphRaise (args 0))
      (P := fun raised _ => E raised source) inside
  exact model.set_exists (P := fun x => model.IsGraphType x ∧ E (model.graphRaise x) source)
    ((model.isGraphType_defined (fun _ : Fin 1 => 0) 0).and member)

/-- Every represented subset of a stable represented collection is the exact
extension of a graph type. No choice of unrepresented preimages is used. -/
theorem graph_glue_stable_subset {source subset : V}
    (contained : ∀x, E x source → model.IsGraphType x)
    (stable : model.GraphStable source) (included : Subset E subset source) :
    ∃result, model.IsGraphType result ∧ ∀y, model.GraphMembership y result ↔ E y subset := by
  let types : Fin 2 → Int := Fin.cases 6 (fun _ => 0)
  have raised : Definable E types (fun args => model.graphRaise (args 1) = args 0) :=
    model.graphRaise_defined 1 0 rfl
  have member : Definable E types (fun args => E (args 0) subset) := Definable.mem_parameter 0 subset
  have selected := raised.substitute (f := fun args => model.graphRaise (args 0))
    (P := fun raised _ => E raised subset) member
  obtain ⟨preimage,_,preimageSpec⟩ := model.set_exists
    (P := fun x => E x source ∧ E (model.graphRaise x) subset)
    ((Definable.mem_parameter 0 source).and selected)
  obtain ⟨result,typeResult,spec⟩ := model.graph_gluing preimage
    (fun x hx => contained x ((preimageSpec x).mp hx).1)
  refine ⟨result,typeResult,?_⟩
  intro y
  apply (spec y).trans
  constructor
  · rintro ⟨x,member,same⟩
    exact same ▸ ((preimageSpec x).mp member).2
  · intro member
    obtain ⟨x,inSource,same⟩ := model.graphStable_preimage stable (included y member)
    exact ⟨x,(preimageSpec x).mpr ⟨inSource,same.symm ▸ member⟩,same⟩

/-- Setwise invariance suffices to glue a fixed root: raising the root
raises exactly its members. This does not assert that each member is fixed. -/
theorem graph_glue_stable {source : V}
    (contained : ∀x, E x source → model.IsGraphType x) (stable : model.GraphStable source) :
    ∃result, model.GraphFixed result ∧ ∀y, model.GraphMembership y result ↔ E y source := by
  obtain ⟨result,typeResult,spec⟩ := model.graph_gluing source contained
  have members := fun y => (spec y).trans (stable y).symm
  refine ⟨result,⟨typeResult,?_⟩,members⟩
  apply model.graphMembership_extensional (model.graphRaise_isGraphType result) typeResult
  intro y
  rw [model.graphRaise_members]
  exact (exists_congr (fun z => and_congr (members z) Iff.rfl)).trans (spec y).symm

/-- Gluing a represented collection of fixed types gives a fixed type. -/
theorem graph_glue_fixed {source : V} (fixed : ∀x, E x source → model.GraphFixed x) :
    ∃result, model.GraphFixed result ∧ ∀y, model.GraphMembership y result ↔ E y source :=
  model.graph_glue_stable (fun x hx => (fixed x hx).1) (model.graphStable_of_fixed fixed)

/-- Represent a stratified predicate on fixed arguments. Glue the graph types
satisfying the predicate, not the subclass of fixed ones. On fixed inputs
injectivity cancels the raising introduced by gluing. The root may be nonfixed. -/
theorem graph_class_representation_of_definable {P : V → Prop}
    (defined : Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0))) :
    ∃witness, model.IsGraphType witness ∧ ∀x, model.GraphFixed x →
      (model.GraphMembership x witness ↔ P x) := by
  obtain ⟨source,_,spec⟩ := model.set_exists (P := fun z => model.IsGraphType z ∧ P z)
    ((model.isGraphType_defined _ 0).and defined)
  obtain ⟨witness,typed,members⟩ := model.graph_gluing source (fun z hz => ((spec z).mp hz).1)
  refine ⟨witness,typed,?_⟩
  intro x fixed
  apply (members x).trans
  constructor
  · rintro ⟨z,hz,equal⟩
    obtain ⟨typeZ,property⟩ := (spec z).mp hz
    exact model.graphRaise_injective typeZ fixed.1 (equal.trans fixed.2.symm) ▸ property
  · exact fun h => ⟨x,(spec x).mpr ⟨fixed.1,h⟩,fixed.2⟩

/-- The full fixed-type class has no ambient representing set. -/
theorem graph_fixed_not_represented : ¬∃source, ∀x, E x source ↔ model.GraphFixed x := by
  rintro ⟨source,spec⟩
  obtain ⟨result,fixed,members⟩ := model.graph_glue_fixed (fun x hx => (spec x).mp hx)
  exact model.graphMembership_wellFounded.irrefl model.pairing result
    ((members result).mpr ((spec result).mpr fixed))

end OpenTuring.Theory.NFU.SetModel
