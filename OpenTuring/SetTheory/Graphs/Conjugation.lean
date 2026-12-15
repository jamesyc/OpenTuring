module
public import OpenTuring.SetTheory.Graphs.ReverseGraph
public import OpenTuring.SetTheory.Graphs.RelationImages
public import OpenTuring.SetTheory.Graphs.FoundationSyntax

/-! Transport a represented relation along a represented injection. This is
ordinary graph reversal and composition; the image identities require only
that the embedding is defined on the source relation's two endpoint sets. -/
@[expose] public section
namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def relationConjugateDef : SetTheorySemisentence 3 :=
  f“out embedding graph. out = !composeDef (!reverseGraphDef embedding) (!composeDef graph embedding)”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

noncomputable def relationConjugate (embedding graph : V) : V :=
  compose (reverseGraph embedding) (compose graph embedding)

theorem relationConjugate_defines :
    ℒₛₑₜ-function₂[V] (relationConjugate : V → V → V) via relationConjugateDef :=
  .mk fun v => by
    simp [relationConjugateDef,compose_defines.iff,reverseGraph_defines.iff,relationConjugate]

theorem relationConjugate_defined : ℒₛₑₜ-function₂[V] (relationConjugate : V → V → V) :=
  relationConjugate_defines.to_definable

theorem relationConjugate_entry {embedding graph source target : V} :
    (⟨source,target⟩ₖ : V) ∈ relationConjugate embedding graph ↔
      ∃ oldSource oldTarget, (⟨oldSource,source⟩ₖ : V) ∈ embedding ∧
        (⟨oldSource,oldTarget⟩ₖ : V) ∈ graph ∧ (⟨oldTarget,target⟩ₖ : V) ∈ embedding := by
  simp only [relationConjugate,kpair_mem_compose_iff,reverseGraph_entry]
  constructor
  · exact fun ⟨x,first,y,middle,last⟩ => ⟨x,y,first,middle,last⟩
  · exact fun ⟨x,y,first,middle,last⟩ => ⟨x,first,y,middle,last⟩

theorem relationConjugate_reads {embedding graph source target liftedSource liftedTarget : V}
    (injective : Injective embedding) (one : (⟨source,liftedSource⟩ₖ : V) ∈ embedding)
    (two : (⟨target,liftedTarget⟩ₖ : V) ∈ embedding) :
    (⟨liftedSource,liftedTarget⟩ₖ : V) ∈ relationConjugate embedding graph ↔
      (⟨source,target⟩ₖ : V) ∈ graph := by
  constructor
  · intro member
    obtain ⟨x,y,first,middle,last⟩ := relationConjugate_entry.mp member
    have sameX := injective x source liftedSource first one
    have sameY := injective y target liftedTarget last two
    exact sameX ▸ sameY ▸ middle
  · exact fun member => relationConjugate_entry.mpr ⟨source,target,one,member,two⟩

theorem relationConjugate_function {embedding graph : V} (function : IsFunction embedding)
    (injective : Injective embedding) (original : IsFunction graph) :
    IsFunction (relationConjugate embedding graph) := by
  let _ := function
  let _ := original
  apply IsFunction.of_mem (X := domain (relationConjugate embedding graph))
    (Y := range (relationConjugate embedding graph))
  apply mem_function.intro
  · intro edge member
    obtain ⟨x,_,y,_,_,same⟩ := mem_compose_iff.mp member
    subst edge
    exact mem_prod_iff.mpr ⟨x,mem_domain_of_kpair_mem member,y,mem_range_of_kpair_mem member,rfl⟩
  · intro x member
    obtain ⟨y,edge⟩ := mem_domain_iff.mp member
    refine ⟨y,edge,?_⟩
    intro z other
    obtain ⟨a,b,first,middle,last⟩ := relationConjugate_entry.mp edge
    obtain ⟨c,d,first',middle',last'⟩ := relationConjugate_entry.mp other
    have sourceEq := injective c a x first' first
    subst c
    have targetEq := IsFunction.unique middle' middle
    subst d
    exact IsFunction.unique last' last

theorem relationConjugate_injective {embedding graph : V} (function : IsFunction embedding)
    (injective : Injective embedding) (original : Injective graph) :
    Injective (relationConjugate embedding graph) :=
  compose_injective (reverseGraph_injective function) (compose_injective original injective)

theorem relationConjugate_domain {embedding graph : V}
    (targets : range graph ⊆ domain embedding) :
    domain (relationConjugate embedding graph) = image embedding (domain graph) := by
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro member
    obtain ⟨y,edge⟩ := mem_domain_iff.mp member
    obtain ⟨a,b,first,middle,_⟩ := relationConjugate_entry.mp edge
    exact mem_relationImage.mpr ⟨a,mem_domain_of_kpair_mem middle,first⟩
  · intro member
    obtain ⟨a,aIn,first⟩ := mem_relationImage.mp member
    obtain ⟨b,middle⟩ := mem_domain_iff.mp aIn
    obtain ⟨y,last⟩ := mem_domain_iff.mp (targets b (mem_range_of_kpair_mem middle))
    exact mem_domain_iff.mpr ⟨y,relationConjugate_entry.mpr ⟨a,b,first,middle,last⟩⟩

theorem relationConjugate_range {embedding graph : V}
    (sources : domain graph ⊆ domain embedding) :
    range (relationConjugate embedding graph) = image embedding (range graph) := by
  apply mem_ext_iff.mpr
  intro y
  constructor
  · intro member
    obtain ⟨x,edge⟩ := mem_range_iff.mp member
    obtain ⟨a,b,_,middle,last⟩ := relationConjugate_entry.mp edge
    exact mem_relationImage.mpr ⟨b,mem_range_of_kpair_mem middle,last⟩
  · intro member
    obtain ⟨b,bIn,last⟩ := mem_relationImage.mp member
    obtain ⟨a,middle⟩ := mem_range_iff.mp bIn
    obtain ⟨x,first⟩ := mem_domain_iff.mp (sources a (mem_domain_of_kpair_mem middle))
    exact mem_range_iff.mpr ⟨x,relationConjugate_entry.mpr ⟨a,b,first,middle,last⟩⟩

end OpenTuring.SetTheory.Graphs
