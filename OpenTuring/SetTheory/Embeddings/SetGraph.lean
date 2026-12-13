module
public import OpenTuring.Logic.SatisfactionSemantics

open OpenTuring.Logic.Membership

/-! Elementarity for graphs coded as sets in a membership model. -/
@[expose] public section

namespace OpenTuring.SetTheory.Embeddings

open OpenTuring.Logic.FirstOrder.Internal
open OpenTuring.SetTheory.Arithmetic

variable {V : Type u} (E : V → V → Prop)

/-- Preservation for internally coded syntax, with a truth table for each carrier. -/
def CodedElementaryBetween (omega domain codomain graph : V) : Prop :=
  ∀ arity count rows, SyntaxCode E omega arity count rows →
    ∃ sourceTruth targetTruth,
      TruthSet E arity count rows domain sourceTruth ∧
      TruthSet E arity count rows codomain targetTruth ∧
      ∀ i, E i count → ∀ source target,
        FunctionInto E source arity domain → FunctionInto E target arity codomain →
        MappedAssignment E arity graph source target →
        (At E sourceTruth i source ↔ At E targetTruth i target)

structure SetGraphEmbedding (omega domain codomain graph : V) : Prop where
  mapping : FunctionInto E graph domain codomain
  elementary : CodedElementaryBetween E omega domain codomain graph

variable {E} {omega domain codomain graph : V}

theorem SetGraphEmbedding.of_self (mapping : FunctionInto E graph domain domain)
    (elementary : InternallyElementaryOn E omega domain graph) :
    SetGraphEmbedding E omega domain domain graph :=
  ⟨mapping, fun arity count rows code => by
    obtain ⟨truth, laws, preserves⟩ := elementary arity count rows code
    exact ⟨truth, truth, laws, laws, preserves⟩⟩

theorem SetGraphEmbedding.image_mem (j : SetGraphEmbedding E omega domain codomain graph)
    {x y : V} (source : E x domain) (edge : At E graph x y) : E y codomain :=
  j.mapping.2 x source y edge

/-- Images of members of the smaller source belong to the smaller target. -/
def SetGraphEmbedding.ClosedOn (_ : SetGraphEmbedding E omega domain codomain graph)
    (source target : V) : Prop :=
  ∀ x y, E x source → At E graph x y → E y target

/-- A moved ordinal whose predecessors in the graph domain are fixed. -/
def SetGraphEmbedding.IsCriticalPoint (_ : SetGraphEmbedding E omega domain codomain graph)
    (point : V) : Prop :=
  OrdinalLike E point ∧ E point domain ∧ (∃ image, At E graph point image ∧ image ≠ point) ∧
    ∀ x, E x point → E x domain → At E graph x x

/-- A coded restriction, with its own domain, codomain and elementarity proof. -/
structure SetGraphRestriction (_ : SetGraphEmbedding E omega domain codomain graph)
    (source target restricted : V) : Prop where
  source_mem : ∀ x, E x source → E x domain
  target_mem : ∀ y, E y target → E y codomain
  agrees : ∀ x y, At E restricted x y ↔ E x source ∧ At E graph x y
  embedding : SetGraphEmbedding E omega source target restricted

theorem SetGraphRestriction.closed {j : SetGraphEmbedding E omega domain codomain graph}
    {source target restricted : V} (r : SetGraphRestriction j source target restricted) :
    j.ClosedOn source target :=
  fun x y member edge => r.embedding.image_mem member ((r.agrees x y).mpr ⟨member, edge⟩)

end OpenTuring.SetTheory.Embeddings
