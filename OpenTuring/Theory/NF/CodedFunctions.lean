module
public import OpenTuring.Logic.StratifiedDefinitions.FunctionSubstitution
public import OpenTuring.Theory.NF.Definability
public import OpenTuring.SetTheory.Membership.CodedFunctions

/-! Stratified total-function graphs using a homogeneous pair encoding. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E : V → V → Prop} {pair : V → V → V}

namespace Definable

theorem codePair {n : Nat} {types : Fin n → Int}
    (defined : Definable E (fun _ : Fin 3 => 0) (fun args => pair (args 0) (args 1) = args 2))
    (x y p : Fin n) (first : types x = types y) (second : types x = types p) :
    Definable E types (fun args => pair (args x) (args y) = args p) :=
  defined.binary x y p first second

theorem codePair_parameter {n : Nat} {types : Fin n → Int}
    (defined : Definable E (fun _ : Fin 3 => 0) (fun args => pair (args 0) (args 1) = args 2))
    (x p : Fin n) (same : types x = types p) (value : V) :
    Definable E types (fun args => pair (args x) value = args p) := by
  have h : Definable E (Fin.cases (types x) types)
      (fun args => pair (args x.succ) (args 0) = args p.succ) :=
    defined.codePair x.succ 0 p.succ rfl (by simpa using same)
  exact (h.instantiate (types x) value).congr (fun _ => Iff.rfl)

theorem codedAt {n : Nat} {types : Fin n → Int} [Nonempty V]
    (defined : Definable E (fun _ : Fin 3 => 0) (fun args => pair (args 0) (args 1) = args 2))
    (graph x y : Fin n) (same : types x = types y) (next : types graph = types x + 1) :
    Definable E types (fun args => E (pair (args x) (args y)) (args graph)) := by
  have code : Definable E (Fin.cases (types x) types)
      (fun args => pair (args x.succ) (args y.succ) = args 0) :=
    defined.codePair x.succ y.succ 0 (by simpa using same) rfl
  have member : Definable E (Fin.cases (types x) types)
      (fun args => E (args 0) (args graph.succ)) := mem 0 graph.succ (by simpa using next.symm)
  apply (code.and member).ex_first.congr
  intro args
  change (∃ p, pair (args x) (args y) = p ∧ E p (args graph)) ↔ _
  exact ⟨fun ⟨p, same, member⟩ => same.symm ▸ member, fun member => ⟨_, rfl, member⟩⟩

theorem totalGraph {n : Nat} {types : Fin n → Int} [Nonempty V]
    (defined : Definable E (fun _ : Fin 3 => 0) (fun args => pair (args 0) (args 1) = args 2))
    (graph : Fin n) : Definable E types (fun args => TotalGraph E pair (args graph)) := by
  let t := types graph - 1
  let inner2 : Fin (n+2) → Int := Fin.cases t (Fin.cases t types)
  have value : Definable E inner2
      (fun args => E (pair (args (0 : Fin (n+1)).succ) (args 0)) (args graph.succ.succ)) :=
    defined.codedAt graph.succ.succ (0 : Fin (n+1)).succ 0 rfl
      (by change types graph = types graph - 1 + 1; omega)
  have total := value.ex_first.all_first
  let inner3 : Fin (n+3) → Int := Fin.cases t inner2
  have first : Definable E inner3 (fun args =>
      E (pair (args (0 : Fin (n+1)).succ.succ) (args (0 : Fin (n+2)).succ)) (args graph.succ.succ.succ)) :=
    defined.codedAt graph.succ.succ.succ (0 : Fin (n+1)).succ.succ (0 : Fin (n+2)).succ rfl
      (by change types graph = types graph - 1 + 1; omega)
  have second : Definable E inner3 (fun args =>
      E (pair (args (0 : Fin (n+1)).succ.succ) (args 0)) (args graph.succ.succ.succ)) :=
    defined.codedAt graph.succ.succ.succ (0 : Fin (n+1)).succ.succ 0 rfl
      (by change types graph = types graph - 1 + 1; omega)
  have equal : Definable E inner3 (fun args => args (0 : Fin (n+2)).succ = args 0) :=
    eq (0 : Fin (n+2)).succ 0 rfl
  have unique := (first.imp (second.imp equal)).all_first.all_first.all_first
  have pairCode : Definable E inner3 (fun args =>
      pair (args (0 : Fin (n+2)).succ) (args 0) = args (0 : Fin (n+1)).succ.succ) :=
    defined.codePair (0 : Fin (n+2)).succ 0 (0 : Fin (n+1)).succ.succ rfl rfl
  have paired := pairCode.ex_first.ex_first
  have member : Definable E (Fin.cases t types) (fun args => E (args 0) (args graph.succ)) :=
    mem 0 graph.succ (by change types graph - 1 + 1 = types graph; omega)
  have onlyPairs := (member.imp paired).all_first
  exact (total.and (unique.and onlyPairs)).congr
    (fun _ => ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.total, h.unique, h.onlyPairs⟩⟩)

theorem characteristicMember {n : Nat} {types : Fin n → Int} [Nonempty V]
    (defined : Definable E (fun _ : Fin 3 => 0) (fun args => pair (args 0) (args 1) = args 2))
    (yes no : V) (domain p : Fin n) (next : types domain = types p + 1) :
    Definable E types (fun args => CharacteristicMember E pair yes no (args domain) (args p)) := by
  have member : Definable E (Fin.cases (types p) types)
      (fun args => E (args 0) (args domain.succ)) := mem 0 domain.succ (by simpa using next.symm)
  have yesPair : Definable E (Fin.cases (types p) types)
      (fun args => pair (args 0) yes = args p.succ) := defined.codePair_parameter 0 p.succ rfl yes
  have noPair : Definable E (Fin.cases (types p) types)
      (fun args => pair (args 0) no = args p.succ) := defined.codePair_parameter 0 p.succ rfl no
  exact ((member.and yesPair).or (member.not.and noPair)).ex_first

theorem characteristicGraph {n : Nat} {types : Fin n → Int} [Nonempty V]
    (defined : Definable E (fun _ : Fin 3 => 0) (fun args => pair (args 0) (args 1) = args 2))
    (yes no : V) (domain graph : Fin n) (same : types domain = types graph) :
    Definable E types (fun args => CharacteristicGraph E pair yes no (args domain) (args graph)) := by
  have member : Definable E (Fin.cases (types graph - 1) types)
      (fun args => E (args 0) (args graph.succ)) := mem 0 graph.succ (by simp)
  have body : Definable E (Fin.cases (types graph - 1) types)
      (fun args => CharacteristicMember E pair yes no (args domain.succ) (args 0)) :=
    defined.characteristicMember yes no domain.succ 0 (by simp [same])
  exact (member.iff body).all_first

end Definable

theorem SetModel.characteristic_exists (model : SetModel E)
    (defined : Definable E (fun _ : Fin 3 => 0) (fun args => pair (args 0) (args 1) = args 2))
    (yes no domain : V) : ∃ graph, CharacteristicGraph E pair yes no domain graph := by
  letI := model.nonempty
  have body : Definable E (Fin.cases 1 (fun _ : Fin 1 => 0))
      (fun args => CharacteristicMember E pair yes no (args 0) (args 1)) :=
    defined.characteristicMember yes no 0 1 rfl
  have predicate : Definable E (fun _ : Fin 1 => 0)
      (fun args => CharacteristicMember E pair yes no domain (args 0)) := body.instantiate 1 domain
  exact predicate.set_exists model

end OpenTuring.Theory.NF
