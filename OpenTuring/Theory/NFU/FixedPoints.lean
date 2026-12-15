module
public import OpenTuring.Theory.NFU.GraphClosure
public import OpenTuring.SetTheory.Membership.InterpretedPairs

/-! Fixed graph types and their membership relation. Empty and pairing
use gluing directly. Hereditary fixedness is equivalent to a property of
represented stable transitive collections, without using graph ranks. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def FixedPoint := {x : V // model.GraphFixed x}

def FixedMembership (x y : model.FixedPoint) : Prop := model.GraphMembership x.val y.val

theorem fixedEmpty_exists : ∃empty, model.GraphFixed empty ∧ ∀x, ¬model.GraphMembership x empty := by
  obtain ⟨empty,fixed,spec⟩ := model.graph_glue_fixed
    (source := model.empty) (fun x member => False.elim (model.empty_spec x member))
  exact ⟨empty,fixed,fun x member => model.empty_spec x ((spec x).mp member)⟩

noncomputable def fixedEmpty : model.FixedPoint :=
  ⟨model.fixedEmpty_exists.choose,model.fixedEmpty_exists.choose_spec.1⟩

theorem fixedEmpty_spec (x : V) : ¬model.GraphMembership x model.fixedEmpty.val :=
  model.fixedEmpty_exists.choose_spec.2 x

noncomputable instance fixedPoint_nonempty : Nonempty model.FixedPoint := ⟨model.fixedEmpty⟩

theorem fixedPair_exists (a b : model.FixedPoint) :
    ∃p, model.GraphFixed p ∧ Pair model.GraphMembership a.val b.val p := by
  obtain ⟨source,pair⟩ := model.pairing a.val b.val
  have fixed : ∀x, E x source → model.GraphFixed x := by
    intro x member
    rcases (pair x).mp member with same | same
    · exact same.symm ▸ a.property
    · exact same.symm ▸ b.property
  obtain ⟨p,fixedP,spec⟩ := model.graph_glue_fixed fixed
  exact ⟨p,fixedP,fun x => (spec x).trans (pair x)⟩

theorem fixed_pairs : Pairing model.FixedMembership := by
  intro a b
  obtain ⟨p,fixedP,spec⟩ := model.fixedPair_exists a b
  refine ⟨⟨p,fixedP⟩,?_⟩
  intro x
  exact (spec x.val).trans ⟨fun h => h.elim (fun same => .inl (Subtype.ext same))
    (fun same => .inr (Subtype.ext same)),fun h => h.elim
      (fun same => .inl (congrArg Subtype.val same)) (fun same => .inr (congrArg Subtype.val same))⟩

theorem graphPair_defined {n : Nat} {types : Fin n → Int} (x y p : Fin n)
    (same : types x = types y) (result : types p = types x) :
    Definable E types (fun args => Pair model.GraphMembership (args x) (args y) (args p)) :=
  Definable.interpretedPair (model.graphMembership_defined 0 1 rfl) x y p same result

theorem graphOrderedPair_defined {n : Nat} {types : Fin n → Int} (x y p : Fin n)
    (same : types x = types y) (result : types p = types x) :
    Definable E types (fun args => OrderedPair model.GraphMembership (args x) (args y) (args p)) :=
  Definable.interpretedOrderedPair (model.graphMembership_defined 0 1 rfl) x y p same result

theorem graph_members_exists (a : V) :
    ∃source, S source ∧ ∀x, E x source ↔ model.GraphMembership x a :=
  model.set_exists (P := fun x => model.GraphMembership x a)
    ((model.graphMembership_defined (types := fun _ : Fin 2 => 0) 1 0 rfl).fix_first a)

variable (stableFixed : ∀source, (∀x, E x source → model.IsGraphType x) → model.GraphStable source →
  model.GraphTransitive source → ∀x, E x source → model.GraphFixed x)
include stableFixed

theorem fixed_member {a x : V} (fixedA : model.GraphFixed a) (member : model.GraphMembership x a) :
    model.GraphFixed x :=
  stableFixed _ (model.graphClosure_contained fixedA.1) (model.graphClosure_stable fixedA)
    (model.graphClosure_transitive a) x
    (model.graphClosure_transitive a a (model.graphClosure_contains a) x member)

omit stableFixed in
/-- An extension can supply hereditary fixedness in place of pointwise
fixedness on all represented stable transitive collections. -/
theorem stableFixed_iff_fixedMembers :
    (∀source, (∀x, E x source → model.IsGraphType x) → model.GraphStable source →
      model.GraphTransitive source → ∀x, E x source → model.GraphFixed x) ↔
    (∀{a x}, model.GraphFixed a → model.GraphMembership x a → model.GraphFixed x) := by
  constructor
  · intro h a x
    exact model.fixed_member h
  · intro h source contained stable _ x hx
    obtain ⟨result,hr,spec⟩ := model.graph_glue_stable contained stable
    exact h hr ((spec x).mpr hx)

end OpenTuring.Theory.NFU.SetModel
