module

public import OpenTuring.Theory.NFU.RelationGraph
public import OpenTuring.Theory.NFU.TypeRaising
public import OpenTuring.SetTheory.Graphs.Homogeneous.Bisimulation
public import OpenTuring.Logic.StratifiedDefinitions.FunctionSubstitution

/-! Represented well-founded pointed graphs in NFU.

Vertices have relative type zero, graph relations type three, pointed codes
type five, and bisimulation classes type six. All displayed classes are actual
comprehension sets. Well-foundedness here is internal well-foundedness over
represented sets, so externally ill-founded models are included.
-/

@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

noncomputable def pointedCode (relation root : V) : V :=
  model.orderedPair relation (model.raiseObject 3 root)

omit [Nonempty V] in
theorem pointedCode_injective {r a s b : V}
    (same : model.pointedCode r a = model.pointedCode s b) : r = s ∧ a = b := by
  obtain ⟨relations, roots⟩ := model.orderedPair_injective same
  exact ⟨relations, model.raiseObject_injective 3 roots⟩

theorem pointedCode_defined {n : Nat} {types : Fin n → Int} (r a code : Fin n)
    (relationLevel : types r = types a + 3) (codeLevel : types code = types a + 5) :
    Definable E types (fun args => model.pointedCode (args r) (args a) = args code) := by
  let inner : Fin (n+1) → Int := Fin.cases (types a + 3) types
  have raised : Definable E inner
      (fun args => model.raiseObject 3 (args a.succ) = args 0) :=
    model.raiseObject_defined 3 a.succ 0 rfl
  have paired : Definable E inner
      (fun args => model.orderedPair (args r.succ) (args 0) = args code.succ) :=
    model.orderedPair_defined r.succ 0 (code.succ)
      (by change types r = types a + 3; exact relationLevel)
      (by change types code = types r + 2; omega)
  exact raised.substitute (f := fun args => model.raiseObject 3 (args a))
    (P := fun value args => model.orderedPair (args r) value = args code) paired

def GraphClassMember (relation root code : V) : Prop :=
  ∃ other vertex, InternallyWellFounded E (At E other) ∧
    Bisimilar E relation other root vertex ∧ model.pointedCode other vertex = code

theorem graphClassMember_defined {n : Nat} {types : Fin n → Int} (r a code : Fin n)
    (relationLevel : types r = types a + 3) (codeLevel : types code = types a + 5) :
    Definable E types (fun args => model.GraphClassMember (args r) (args a) (args code)) := by
  let inner : Fin (n+2) → Int := Fin.cases (types a) (Fin.cases (types a + 3) types)
  have founded : Definable E inner
      (fun args => InternallyWellFounded E (At E (args (0 : Fin (n+1)).succ))) :=
    Definable.internallyWellFounded (0 : Fin (n+1)).succ
  have related : Definable E inner
      (fun args => Bisimilar E (args r.succ.succ) (args (0 : Fin (n+1)).succ)
        (args a.succ.succ) (args 0)) :=
    Definable.bisimilar r.succ.succ (0 : Fin (n+1)).succ a.succ.succ 0 rfl
      (by change types r = types a + 3; exact relationLevel) rfl
  have coded : Definable E inner
      (fun args => model.pointedCode (args (0 : Fin (n+1)).succ) (args 0) = args code.succ.succ) :=
    model.pointedCode_defined (0 : Fin (n+1)).succ 0 code.succ.succ rfl
      (by change types code = types a + 5; exact codeLevel)
  exact (founded.and (related.and coded)).ex_first.ex_first

theorem graphType_exists (relation root : V) :
    ∃ graphType, S graphType ∧ ∀ code, E code graphType ↔ model.GraphClassMember relation root code := by
  let types : Fin 3 → Int := Fin.cases 3 (Fin.cases 0 (fun _ => 5))
  have defined : Definable E types
      (fun args => model.GraphClassMember (args 0) (args 1) (args 2)) :=
    model.graphClassMember_defined 0 1 2 rfl rfl
  exact model.set_exists (defined.fix_first relation |>.fix_first root)

noncomputable def graphType (relation root : V) : V :=
  (model.graphType_exists relation root).choose

theorem graphType_set (relation root : V) : S (model.graphType relation root) :=
  (model.graphType_exists relation root).choose_spec.1

theorem mem_graphType (relation root code : V) :
    E code (model.graphType relation root) ↔ model.GraphClassMember relation root code :=
  (model.graphType_exists relation root).choose_spec.2 code

theorem mem_graphType_code (relation root other vertex : V) :
    E (model.pointedCode other vertex) (model.graphType relation root) ↔
      InternallyWellFounded E (At E other) ∧ Bisimilar E relation other root vertex := by
  rw [model.mem_graphType]
  constructor
  · rintro ⟨r, a, founded, related, same⟩
    obtain ⟨rfl, rfl⟩ := model.pointedCode_injective same
    exact ⟨founded, related⟩
  · exact fun ⟨founded, related⟩ => ⟨other, vertex, founded, related, rfl⟩

theorem graphType_self_member {relation : V}
    (founded : InternallyWellFounded E (At E relation)) (root : V) :
    E (model.pointedCode relation root) (model.graphType relation root) :=
  (model.mem_graphType_code relation root relation root).mpr
    ⟨founded, model.homogeneousGraphs.bisimilar_refl relation root⟩

theorem graphType_eq_iff {r s : V} (_rFounded : InternallyWellFounded E (At E r))
    (sFounded : InternallyWellFounded E (At E s)) (a b : V) :
    model.graphType r a = model.graphType s b ↔ Bisimilar E r s a b := by
  constructor
  · intro same
    have member := model.graphType_self_member sFounded b
    rw [← same] at member
    exact ((model.mem_graphType_code r a s b).mp member).2
  · intro related
    apply model.extensional (model.graphType_set r a) (model.graphType_set s b)
    intro code
    rw [model.mem_graphType, model.mem_graphType]
    constructor
    · rintro ⟨other, vertex, founded, linked, coded⟩
      exact ⟨other, vertex, founded, model.homogeneousGraphs.bisimilar_trans
        (model.homogeneousGraphs.bisimilar_symm related) linked, coded⟩
    · rintro ⟨other, vertex, founded, linked, coded⟩
      exact ⟨other, vertex, founded, model.homogeneousGraphs.bisimilar_trans related linked, coded⟩

theorem graphType_defined {n : Nat} {types : Fin n → Int} (r a result : Fin n)
    (relationLevel : types r = types a + 3) (resultLevel : types result = types a + 6) :
    Definable E types (fun args => model.graphType (args r) (args a) = args result) := by
  let inner : Fin (n+1) → Int := Fin.cases (types a + 5) types
  have member : Definable E inner
      (fun args => E (args 0) (args result.succ)) :=
    Definable.mem 0 result.succ (by change types a + 5 + 1 = types result; omega)
  have classMember : Definable E inner
      (fun args => model.GraphClassMember (args r.succ) (args a.succ) (args 0)) :=
    model.graphClassMember_defined r.succ a.succ 0
      (by change types r = types a + 3; exact relationLevel) rfl
  have resultSet := model.set_defined types result
  apply (resultSet.and (member.iff classMember).all_first).congr
  intro args
  change (S (args result) ∧ ∀ code, E code (args result) ↔
    model.GraphClassMember (args r) (args a) code) ↔ _
  constructor
  · rintro ⟨setResult, correct⟩
    exact model.extensional (model.graphType_set _ _) setResult
      (fun code => (model.mem_graphType _ _ code).trans (correct code).symm)
  · intro same
    exact ⟨same ▸ model.graphType_set _ _, fun code => same ▸ model.mem_graphType _ _ code⟩

theorem graphType_parameter_defined (relation : V) {n : Nat} {types : Fin n → Int}
    (a result : Fin n) (level : types result = types a + 6) :
    Definable E types (fun args => model.graphType relation (args a) = args result) := by
  have body : Definable E (Fin.cases (types a + 3) types)
      (fun args => model.graphType (args 0) (args a.succ) = args result.succ) :=
    model.graphType_defined 0 a.succ result.succ rfl (by simpa using level)
  exact (body.fix_first relation).congr (fun _ => Iff.rfl)

omit [Nonempty V] in
/-- Internal well-founded induction uses only a stratified counterexample set. -/
theorem graph_induction (model : SetModel S E) {relation : V} (founded : InternallyWellFounded E (At E relation))
    {P : V → Prop} {level : Int}
    (defined : Definable E (fun _ : Fin 1 => level) (fun args => P (args 0)))
    (step : ∀ x, (∀ y, At E relation y x → P y) → P x) : ∀ x, P x := by
  obtain ⟨bad, _, members⟩ := model.set_exists (P := fun x => ¬P x) (t := level) defined.not
  exact founded.induction ⟨bad, members⟩ step

def IsGraphType (x : V) : Prop :=
  ∃ relation root, InternallyWellFounded E (At E relation) ∧ model.graphType relation root = x

theorem isGraphType_defined {n : Nat} (types : Fin n → Int) (x : Fin n) :
    Definable E types (fun args => model.IsGraphType (args x)) := by
  let inner : Fin (n+2) → Int := Fin.cases (types x - 6) (Fin.cases (types x - 3) types)
  have founded : Definable E inner
      (fun args => InternallyWellFounded E (At E (args (0 : Fin (n+1)).succ))) :=
    Definable.internallyWellFounded (0 : Fin (n+1)).succ
  have value : Definable E inner
      (fun args => model.graphType (args (0 : Fin (n+1)).succ) (args 0) = args x.succ.succ) :=
    model.graphType_defined (0 : Fin (n+1)).succ 0 x.succ.succ
      (by change types x - 3 = (types x - 6) + 3; omega)
      (by change types x = (types x - 6) + 6; omega)
  exact (founded.and value).ex_first.ex_first

theorem graphTypes_exists : ∃ types, S types ∧ ∀ x, E x types ↔ model.IsGraphType x :=
  model.set_exists (model.isGraphType_defined (fun _ : Fin 1 => 0) 0)

noncomputable def graphTypes : V := model.graphTypes_exists.choose

theorem mem_graphTypes (x : V) : E x model.graphTypes ↔ model.IsGraphType x :=
  model.graphTypes_exists.choose_spec.2 x

end SetModel
end OpenTuring.Theory.NFU
