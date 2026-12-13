module
public import OpenTuring.Logic.Membership.ExtensionModels
public import OpenTuring.Theory.ZF.SchemaScope
public import OpenTuring.Theory.ZF.Deduction
public import OpenTuring.Theory.Berkeley.ZF
public import OpenTuring.Theory.ZF.FoundationModels
public import OpenTuring.Theory.Berkeley.CriticalBound
public import OpenTuring.Theory.Berkeley.GraphFromEmbedding
public import OpenTuring.SetTheory.Graphs.RelationalMovement
public import OpenTuring.SetTheory.Graphs.TruthMapExtraction

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Theory.Berkeley

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder OpenTuring.SetTheory OpenTuring.SetTheory.Graph
open OpenTuring.SetTheory.Graph (GraphSentenceMeaning)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "memRel" => (fun x y : V => x ∈ y)

theorem restrictable_movement_of_graphSentence (graph : GraphSentenceMeaning memRel) :
    HasRestrictableMovingSet (ω : V) := by
  obtain ⟨a,movement⟩ := OpenTuring.SetTheory.Graph.graphSentence_has_relational_movement graph
  refine ⟨a,fun D transD aD => ?_⟩
  let N := truthAmbient (ω : V) D
  have transN := truthAmbient_transitive (ω : V) D
  have dN := (truthAmbient_parameters (ω : V) D).2.1
  have sub : a ⊆ N := fun x xa => transN.transitive D dN x (transD.transitive a aD x xa)
  obtain ⟨j,map,z,za,moved⟩ :=
    movement N transN sub 6 (truthPredicate (ω : V) D) (truthPredicate_definable _ _)
  have h := map.toTruthMap ((Arithmetic.omega_iff (ω : V)).mpr rfl)
  obtain ⟨r,embedding,read⟩ := h.restrictable transD
  exact ⟨r,embedding,z,za,fun fixed => moved ((read z z).mp fixed).2⟩

theorem graphSentence_iff_berkeleyAxiom (env : Nat → V) :
    GraphSentenceMeaning memRel ↔ eval memRel berkeleyAxiom env :=
  ⟨fun graph => berkeleyAxiom_of_restrictable_movement (restrictable_movement_of_graphSentence graph) env,
    graphSentence_of_berkeley⟩

/-- Calibrate a closed membership sentence whose interpretation is the self-coded
graph condition. Its emitted syntax may differ between proof enumerators. -/
theorem extensionConsistent_iff_of_graph {p : Formula} (closed : Closed p)
    (reads : ∀ {U : Type} (mem : U → U → Prop), Nonempty U → OpenTuring.Theory.ZF.Model mem →
      ∀ s : Nat → U,
      eval mem p s ↔ GraphSentenceMeaning mem) :
    OpenTuring.Logic.Membership.Theory.Consistent (OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.ZF.Axiom p) ↔ zfBerkeley.Consistent := by
  apply OpenTuring.Logic.Membership.Theory.consistent_adjoin_iff_of_eval_iff OpenTuring.Theory.ZF.Axiom
    (fun _ => OpenTuring.Theory.ZF.Axiom.closed) OpenTuring.Theory.ZF.equalityDerivations closed berkeleyAxiom_closed
  intro U mem inhabited zf s
  letI : Nonempty U := inhabited
  letI : SetStructure U := ⟨fun y x => mem x y⟩
  letI : U↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := OpenTuring.Theory.ZF.models_foundationZF_of_satisfiesZF zf
  exact (reads mem inhabited zf s).trans (graphSentence_iff_berkeleyAxiom s)

end OpenTuring.Theory.Berkeley
