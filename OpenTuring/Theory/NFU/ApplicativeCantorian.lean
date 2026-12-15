module
public import OpenTuring.Theory.NFU.CantorianReadback
public import OpenTuring.Theory.NFU.ReadbackGraph
public import OpenTuring.Theory.NFU.CantorianDescent

/-! Full Cantorian Sets in the Boolean membership interpretation.

The local READ law is the exact conclusion supplied by the numerical seventh
row. From an arbitrary internal Cantorian bijection this theorem lifts twice,
constructs the typed U/V readers and range selector, forces a successful sample,
forms an actual internal singleton graph, and descends twice. No restriction
to well-orderable sets and no graph of an external class function is assumed.
-/
@[expose] public section

namespace OpenTuring.Theory.NFU
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership
open OpenTuring.SetTheory.Cantorian

variable {A : Type u} {s : Signature A}

/-- The Boolean membership interpretation satisfies the unrestricted CS axiom
whenever its concrete applicative algebra supplies the local READ law. -/
theorem applicative_cantorian (ctx : BooleanContext s) (total : Total s)
    (truth_identity : ∀x, s.app ctx.tester.truth x = x) (base : A)
    (retrieve : ∀x, s.app base (header s x) = K s x)
    (localRead : Readback.Local s base) : Axiom (Membership ctx) := by
  classical
  letI : Nonempty A := ⟨ctx.tester.truth⟩
  let model := applicative_model ctx
  intro source cantorian
  by_cases inhabited : ∃x, Membership ctx x source
  · obtain ⟨x,member⟩ := inhabited
    let once := model.singletons source
    let domain := model.singletons once
    have firstMember : Membership ctx (model.singleton x) once :=
      (model.singletons_spec source _).mpr ⟨x,member,model.singleton_spec x⟩
    have secondMember : Membership ctx (model.singleton (model.singleton x)) domain :=
      (model.singletons_spec once _).mpr ⟨model.singleton x,firstMember,model.singleton_spec _⟩
    have lifted := model.singletonGraphs.singletons_equinumerous
      (model.singletonGraphs.singletons_equinumerous (model.cantorian_equinumerous cantorian))
    obtain ⟨graph,bijection⟩ := lifted
    let perm : SingletonPermutation model := {
      domain := domain
      graph := graph
      bijection := bijection
      point := model.singleton (model.singleton x)
      point_mem := secondMember }
    have domain_sets (b : A) (belongs : Membership ctx b perm.domain) : IsSet ctx b := by
      obtain ⟨a,_,single⟩ := (model.singletons_spec once b).mp belongs
      exact model.pair_set single
    have outside (b : A) : ¬Membership ctx (header s (K s (K s b))) perm.domain :=
      header_double_constant_outside ctx total truth_identity
        (model.singletons_spec source) (model.singletons_spec once) b
    obtain ⟨selector,action⟩ := perm.selector_exists ctx domain_sets base ctx.tester.truth
    obtain ⟨w,read⟩ := perm.selector_readback ctx action retrieve outside localRead
    obtain ⟨singletonGraph,_,singletonSpec⟩ := ReadbackGraph.canonical_graph ctx perm.domain
      selector w ctx.tester.truth
      (perm.selector_range ctx action)
      (fun b hb => ⟨perm.backward (perm.backward b),perm.selector_onto ctx action hb⟩) read
    have domainStrong : IsStronglyCantorian (Membership ctx) domain := ⟨singletonGraph,singletonSpec⟩
    exact model.stronglyCantorian_of_singletons
      (model.stronglyCantorian_of_singletons domainStrong)
  · exact model.stronglyCantorian_of_empty (fun x member => inhabited ⟨x,member⟩)

end OpenTuring.Theory.NFU
