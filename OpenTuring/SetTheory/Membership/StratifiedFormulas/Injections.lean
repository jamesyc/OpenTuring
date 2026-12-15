module
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Graphs
public import OpenTuring.SetTheory.Membership.Bijection

/-! Stratified formulas for internal function graphs, injections, and
bijections. These syntax witnesses require no NF model or extensionality. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
variable {V : Type u} {E : V → V → Prop}

namespace Definable

/-- A function graph is two type levels above its source set. -/
theorem functionOn {n : Nat} {types : Fin n → Int} [Nonempty V]
    (graph source : Fin n) (level : types graph = types source + 2) :
    Definable E types (fun args => FunctionOn E (args graph) (args source)) := by
  let t := types source - 1
  have value : Definable E (Fin.cases t (Fin.cases t types))
      (fun args => At E (args graph.succ.succ) (args (0 : Fin (n + 1)).succ) (args 0)) :=
    graphAt graph.succ.succ (0 : Fin (n + 1)).succ 0 rfl (by
      simp only [Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have other : Definable E (Fin.cases t (Fin.cases t (Fin.cases t types)))
      (fun args => At E (args graph.succ.succ.succ) (args (0 : Fin (n + 1)).succ.succ) (args 0)) :=
    graphAt graph.succ.succ.succ (0 : Fin (n + 1)).succ.succ 0 rfl (by
      simp only [Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have equal : Definable E (Fin.cases t (Fin.cases t (Fin.cases t types)))
      (fun args => args 0 = args (0 : Fin (n + 2)).succ) := eq 0 (0 : Fin (n + 2)).succ rfl
  have member : Definable E (Fin.cases t types)
      (fun args => E (args 0) (args source.succ)) := mem 0 source.succ (by
      simp only [Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have total := (member.imp (value.and (other.imp equal).all_first).ex_first).all_first
  let boundTypes : Fin (n + 3) → Int := Fin.cases t (Fin.cases t (Fin.cases (t + 2) types))
  have belongs : Definable E boundTypes
      (fun args => E (args (0 : Fin (n + 2)).succ) (args source.succ.succ.succ)) :=
    mem (0 : Fin (n + 2)).succ source.succ.succ.succ (by
      simp only [boundTypes, Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have pair : Definable E boundTypes
      (fun args => OrderedPair E (args (0 : Fin (n + 2)).succ) (args 0) (args (0 : Fin (n + 1)).succ.succ)) :=
    orderedPair (0 : Fin (n + 2)).succ 0 (0 : Fin (n + 1)).succ.succ rfl rfl
  have inGraph : Definable E (Fin.cases (t + 2) types)
      (fun args => E (args 0) (args graph.succ)) :=
    mem 0 graph.succ (by
      simp only [Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have bounded := (inGraph.imp (belongs.and pair).ex_first.ex_first).all_first
  exact (total.and bounded).congr (fun _ => Iff.rfl)

theorem injection {n : Nat} {types : Fin n → Int} [Nonempty V]
    (graph source target : Fin n) (same : types source = types target)
    (level : types graph = types source + 2) :
    Definable E types (fun args => Injection E (args source) (args target) (args graph)) := by
  let t := types source - 1
  have value : Definable E (Fin.cases t (Fin.cases t types))
      (fun args => At E (args graph.succ.succ) (args (0 : Fin (n + 1)).succ) (args 0)) :=
    graphAt graph.succ.succ (0 : Fin (n + 1)).succ 0 rfl (by
      simp only [Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have member : Definable E (Fin.cases t (Fin.cases t types))
      (fun args => E (args 0) (args target.succ.succ)) :=
    mem 0 target.succ.succ (by
      simp only [Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have into := (value.imp member).all_first.all_first
  let inner : Fin (n + 3) → Int := Fin.cases t (Fin.cases t (Fin.cases t types))
  have first : Definable E inner
      (fun args => At E (args graph.succ.succ.succ) (args (0 : Fin (n + 1)).succ.succ) (args 0)) :=
    graphAt graph.succ.succ.succ (0 : Fin (n + 1)).succ.succ 0 rfl (by
      simp only [inner, Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have second : Definable E inner
      (fun args => At E (args graph.succ.succ.succ) (args (0 : Fin (n + 2)).succ) (args 0)) :=
    graphAt graph.succ.succ.succ (0 : Fin (n + 2)).succ 0 rfl (by
      simp only [inner, Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have equal : Definable E inner (fun args => args (0 : Fin (n + 1)).succ.succ = args (0 : Fin (n + 2)).succ) :=
    eq (0 : Fin (n + 1)).succ.succ (0 : Fin (n + 2)).succ rfl
  have injective := (first.imp (second.imp equal)).all_first.all_first.all_first
  exact ((functionOn graph source level).and (into.and injective)).congr (fun _ =>
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.functionOn, h.into, h.unique⟩⟩)

/-- Injection comparison is stratified at equal source and target types. -/
theorem injects {n : Nat} {types : Fin n → Int} [Nonempty V]
    (source target : Fin n) (same : types source = types target) :
    Definable E types (fun args => Injects E (args source) (args target)) := by
  have body : Definable E (Fin.cases (types source + 2) types)
      (fun args => Injection E (args source.succ) (args target.succ) (args 0)) :=
    injection 0 source.succ target.succ (by simpa using same) rfl
  exact body.ex_first

theorem bijection {n : Nat} {types : Fin n → Int} [Nonempty V]
    (graph source target : Fin n) (same : types source = types target)
    (level : types graph = types source + 2) :
    Definable E types (fun args => Bijection E (args source) (args target) (args graph)) := by
  let t := types source - 1
  have value : Definable E (Fin.cases t (Fin.cases t types))
      (fun args => At E (args graph.succ.succ) (args 0) (args (0 : Fin (n + 1)).succ)) :=
    graphAt graph.succ.succ 0 (0 : Fin (n + 1)).succ rfl (by
      simp only [Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have sourceMember : Definable E (Fin.cases t (Fin.cases t types))
      (fun args => E (args 0) (args source.succ.succ)) :=
    mem 0 source.succ.succ (by
      simp only [Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have targetMember : Definable E (Fin.cases t types)
      (fun args => E (args 0) (args target.succ)) :=
    mem 0 target.succ (by
      simp only [Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have onto := (targetMember.imp (sourceMember.and value).ex_first).all_first
  exact ((injection graph source target same level).and onto).congr (fun _ =>
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.toInjection, h.onto⟩⟩)

/-- Equipollence is stratified at equal source and target types. -/
theorem equinumerous {n : Nat} {types : Fin n → Int} [Nonempty V]
    (source target : Fin n) (same : types source = types target) :
    Definable E types (fun args => Equinumerous E (args source) (args target)) := by
  have body : Definable E (Fin.cases (types source + 2) types)
      (fun args => Bijection E (args source.succ) (args target.succ) (args 0)) :=
    bijection 0 source.succ target.succ (by simpa using same) rfl
  exact body.ex_first

end Definable

end OpenTuring.Theory.NF
