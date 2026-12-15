module
public import OpenTuring.SetTheory.Order.DefaultSelection
public import OpenTuring.SetTheory.Graphs.Bijections
public import OpenTuring.SetTheory.Graphs.FunctionGraphValues

/-! Canonical domains and represented enumerations in a definably ordered
set model. The domain is the least set admitting an actual bijection onto
the target; the enumeration is the least such graph. Equipotent targets
have equal domains, while their enumeration graphs may differ. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order.CanonicalEnumeration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (order : DefinableGlobalWellOrder V)

def Candidate (target source : V) : Prop := ∃ graph, Bijection source target graph

theorem candidate_defined : ℒₛₑₜ-relation[V] (Candidate : V → V → Prop) := by
  let _ := bijection_defined (V := V)
  unfold Candidate
  definability

theorem candidate_exists (target : V) : ∃ source, Candidate target source :=
  ⟨target,SetTheory.identity target,Bijection.identity target⟩

noncomputable def domain (target : V) : V :=
  order.select Candidate candidate_defined target

theorem domain_defined : ℒₛₑₜ-function₁[V] (domain order) :=
  order.select_defined candidate_defined

theorem domain_candidate (target : V) : Candidate target (domain order target) :=
  order.select_spec candidate_defined target (candidate_exists target)

theorem domain_minimal {target source graph : V} (map : Bijection source target graph) :
    domain order target = source ∨ order.relation (domain order target) source :=
  order.select_least candidate_defined ⟨graph,map⟩

theorem domain_eq_of_bijection {first second graph : V} (map : Bijection first second graph) :
    domain order first = domain order second := by
  apply order.select_congr
  intro source
  constructor
  · rintro ⟨other,enumeration⟩
    exact ⟨SetTheory.compose other graph,enumeration.compose map⟩
  · rintro ⟨other,enumeration⟩
    exact ⟨SetTheory.compose other (reverseGraph graph),enumeration.compose map.reverse⟩

def Enumerates (target graph : V) : Prop := Bijection (domain order target) target graph

theorem enumerates_defined : ℒₛₑₜ-relation[V] (Enumerates order) := by
  let _ := bijection_defined (V := V)
  let _ := domain_defined order
  unfold Enumerates
  definability

noncomputable def graph (target : V) : V :=
  order.select (Enumerates order) (enumerates_defined order) target

theorem graph_defined : ℒₛₑₜ-function₁[V] (graph order) :=
  order.select_defined (enumerates_defined order)

theorem bijection (target : V) : Bijection (domain order target) target (graph order target) :=
  order.select_spec (enumerates_defined order) target (domain_candidate order target)

theorem graph_minimal {target other : V} (enumeration : Bijection (domain order target) target other) :
    graph order target = other ∨ order.relation (graph order target) other :=
  order.select_least (enumerates_defined order) enumeration

noncomputable def index (target object : V) : V := value (reverseGraph (graph order target)) object

theorem index_defined : ℒₛₑₜ-function₂[V] (index order) := by
  let _ := graph_defined order
  let _ := reverseGraph_defined (V := V)
  unfold index
  definability

theorem index_mem {target object : V} (inside : object ∈ target) :
    index order target object ∈ domain order target := by
  have inverse := (bijection order target).reverse
  exact inverse.range_eq ▸ value_mem_range inverse.function inside

theorem index_entry {target object : V} (inside : object ∈ target) :
    (⟨index order target object,object⟩ₖ : V) ∈ graph order target :=
  reverseGraph_entry.mp (function_value_entry (bijection order target).reverse.function inside)

theorem index_unique {target object position : V}
    (entry : (⟨position,object⟩ₖ : V) ∈ graph order target) :
    index order target object = position := by
  have inside := (mem_of_mem_functions (bijection order target).function entry).2
  exact (bijection order target).injective _ _ _ (index_entry order inside) entry

theorem value_at_index {target object : V} (inside : object ∈ target) :
    value (graph order target) (index order target object) = object := by
  let _ := IsFunction.of_mem (bijection order target).function
  exact value_of_entry (index_entry order inside)

end OpenTuring.SetTheory.Order.CanonicalEnumeration
