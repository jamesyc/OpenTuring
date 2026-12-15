module

public import OpenTuring.Theory.NFU.PointedGraphs
public import OpenTuring.Logic.StratifiedDefinitions.Transposition

/-! Relabelling internal well-founded graphs, and nonsingleton graph types.
Every relabelling and counterexample collection used here is represented by
stratified comprehension. No external well-foundedness or choice of a graph
enumeration is involved.
-/

@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Logic (Transposition.apply)
open NF (Definable)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

include model in
/-- A definable involution relabels a graph without changing its pointed
bisimulation classes or its internal well-foundedness. -/
theorem graph_conjugate {relation : V} (founded : InternallyWellFounded E (At E relation))
    {f : V → V} (involution : ∀ x, f (f x) = x)
    (defined : Definable E (fun _ : Fin 2 => 0) (fun args => f (args 0) = args 1)) :
    ∃ other, InternallyWellFounded E (At E other) ∧
      ∀ root, Bisimilar E relation other root (f root) := by
  have original : Definable E (fun _ : Fin 2 => 0)
      (fun args => At E relation (args 0) (args 1)) :=
    Definable.graph_parameter 0 1 rfl relation
  obtain ⟨other, _, graph⟩ := model.relationGraph_exists
    (R := fun x y => At E relation (f x) (f y)) (defined.pullbackBinary original)
  have lookup : ∀ x y, At E other x y ↔ At E relation (f x) (f y) :=
    fun _ _ => graph.value model.pairing
  have otherFounded : InternallyWellFounded E (At E other) := by
    intro source nonempty
    have function : Definable E (fun _ : Fin 2 => 0) (fun args => f (args 1) = args 0) :=
      defined.unary 1 0 rfl
    have member : Definable E (fun _ : Fin 2 => 0) (fun args => E (args 0) source) :=
      Definable.mem_parameter 0 source
    have preimage := function.homogeneous_substitute (f := fun args => f (args 0))
      (P := fun value _ => E value source) member
    obtain ⟨image, _, imageSpec⟩ := model.set_exists (P := fun x => E (f x) source) (t := 0) preimage
    obtain ⟨point, pointMember⟩ := nonempty
    have lifted : E (f point) image := (imageSpec _).mpr (by simpa only [involution] using pointMember)
    obtain ⟨minimal, minimalMember, least⟩ := founded image ⟨f point, lifted⟩
    refine ⟨f minimal, (imageSpec minimal).mp minimalMember, ?_⟩
    intro x member edge
    have related := (lookup x (f minimal)).mp edge
    rw [involution] at related
    apply least (f x) ((imageSpec (f x)).mpr (by simpa only [involution] using member))
    exact related
  have bridgeDefined : Definable E (fun _ : Fin 2 => 0)
      (fun args => args 0 = f (args 1)) :=
    (defined.unary 1 0 rfl).congr (fun _ => eq_comm)
  obtain ⟨bridge, _, bridgeGraph⟩ := model.relationGraph_exists
    (R := fun x y => x = f y) bridgeDefined
  have valid : Bisimulation (At E relation) (At E other) (fun x y => x = f y) := by
    intro x y same
    constructor
    · intro a edge
      refine ⟨f a, (lookup (f a) y).mpr ?_, (involution a).symm⟩
      simpa only [involution, ← same] using edge
    · intro b edge
      refine ⟨f b, ?_, rfl⟩
      simpa only [← same] using (lookup b y).mp edge
  refine ⟨other, otherFounded, ?_⟩
  intro root
  exact ⟨bridge, valid.congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ => (bridgeGraph.value model.pairing).symm),
    (bridgeGraph.value model.pairing).mpr (involution root).symm⟩

include model in
theorem distinct_object (a : V) : ∃ b, b ≠ a := by
  classical
  have different : model.empty ≠ model.singleton model.empty := by
    intro same
    have member := (model.mem_singleton model.empty model.empty).mpr rfl
    rw [← same] at member
    exact model.empty_spec model.empty member
  by_cases same : a = model.empty
  · exact ⟨model.singleton model.empty, by simpa only [same] using Ne.symm different⟩
  · exact ⟨model.empty, Ne.symm same⟩

/-- Every graph type contains two distinct pointed codes. -/
theorem graphType_two_members {relation : V}
    (founded : InternallyWellFounded E (At E relation)) (root : V) :
    ∃ first second, E first (model.graphType relation root) ∧
      E second (model.graphType relation root) ∧ first ≠ second := by
  classical
  obtain ⟨otherRoot, different⟩ := model.distinct_object root
  obtain ⟨other, otherFounded, linked⟩ := model.graph_conjugate founded
    (OpenTuring.Logic.Transposition.involutive root otherRoot)
    (Definable.transposition root otherRoot 0 1 rfl)
  have related : Bisimilar E relation other root otherRoot := by
    simpa only [OpenTuring.Logic.Transposition.first] using linked root
  refine ⟨model.pointedCode relation root, model.pointedCode other otherRoot,
    model.graphType_self_member founded root,
    (model.mem_graphType_code relation root other otherRoot).mpr ⟨otherFounded, related⟩, ?_⟩
  intro same
  exact different (model.pointedCode_injective same).2.symm

theorem graphType_not_singleton {x : V} (graph : model.IsGraphType x) (a : V) : ¬Pair E a a x := by
  obtain ⟨relation, root, founded, rfl⟩ := graph
  obtain ⟨first, second, firstMember, secondMember, different⟩ := model.graphType_two_members founded root
  intro single
  have firstEq := ((single first).mp firstMember).elim id id
  have secondEq := ((single second).mp secondMember).elim id id
  exact different (firstEq.trans secondEq.symm)

end SetModel
end OpenTuring.Theory.NFU
