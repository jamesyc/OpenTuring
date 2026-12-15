module
public import OpenTuring.Theory.NFU.PowerBounds
public import OpenTuring.Theory.NFU.ExpressionSubstitution
public import OpenTuring.SetTheory.Applicative.RepresentedSets

/-! Internal function graphs in the Boolean applicative interpretation.
Application is represented by finite applicative expressions, rather than
postulated to be definable in the membership language. The resulting graph
injection supplies the second cardinal bound used by the Infinity argument. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.FunctionModel
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal
open OpenTuring.Logic.Membership (pushValue)

variable {A : Type u} {s : Signature A} [Nonempty A]

/-- The full application graph of an expression is a represented set two
levels above that expression. All quantified arguments remain at level zero. -/
theorem applicationGraph_expression (ctx : BooleanContext s) {types : Nat → Int}
    (function : Expression s types 1) :
    ∃expr : Expression s types 3,
      (∀env, IsSet ctx (expr.eval env)) ∧
      ∀env, RelationGraph (Membership ctx) (fun x y => s.app (function.eval env) x = y)
        (expr.eval env) := by
  let memberTypes := pushValue types 2
  let firstTypes := pushValue memberTypes 0
  let bothTypes := pushValue firstTypes 0
  let x : Expression s bothTypes 0 := Expression.varAt 1 0 rfl
  let y : Expression s bothTypes 0 := Expression.varAt 0 0 rfl
  let p : Expression s bothTypes 2 := Expression.varAt 2 2 rfl
  let f : Expression s bothTypes 1 := ((function.weaken 2).weaken 0).weaken 0
  have pairDefined : NF.Definable (Membership ctx)
      (Fin.cases 0 (Fin.cases 0 (fun _ : Fin 1 => 2)))
      (fun args => OrderedPair (Membership ctx) (args 0) (args 1) (args 2)) :=
    NF.Definable.orderedPair 0 1 2 rfl rfl
  have pair := ExpressionSubstitution.of_definable ctx pairDefined
    (Fin.cases x (Fin.cases y (fun _ : Fin 1 => p)))
  have value := BooleanContext.Representable.equality (ctx := ctx) (f.app x) y
  obtain ⟨expr,sets,spec⟩ := representable_sets ctx (level := 2) (value.and pair).ex.ex
  refine ⟨expr,sets,?_⟩
  intro env point
  apply (spec env point).trans
  apply exists_congr
  intro input
  apply exists_congr
  intro output
  change (s.app (f.eval (pushValue (pushValue (pushValue env point) input) output)) input = output ∧
    OrderedPair (Membership ctx) input output point) ↔ _
  simp only [f,Expression.eval_weaken]

/-- A selected application graph, accompanied by actual Boolean sethood. -/
theorem applicationGraph_exists (ctx : BooleanContext s) (f : A) :
    ∃graph, IsSet ctx graph ∧ RelationGraph (Membership ctx) (fun x y => s.app f x = y) graph := by
  obtain ⟨expr,sets,spec⟩ := applicationGraph_expression ctx
    (types := fun _ => 0) (Expression.constant 1 f)
  let env : Nat → A := fun _ => ctx.tester.truth
  exact ⟨expr.eval env,sets env,spec env⟩

noncomputable def applicationGraph (ctx : BooleanContext s) (f : A) : A :=
  (applicationGraph_exists ctx f).choose

theorem applicationGraph_set (ctx : BooleanContext s) (f : A) :
    IsSet ctx (applicationGraph ctx f) := (applicationGraph_exists ctx f).choose_spec.1

theorem applicationGraph_spec (ctx : BooleanContext s) (f : A) :
    RelationGraph (Membership ctx) (fun x y => s.app f x = y) (applicationGraph ctx f) :=
  (applicationGraph_exists ctx f).choose_spec.2

theorem applicationGraph_unique (ctx : BooleanContext s) {f graph : A}
    (setGraph : IsSet ctx graph)
    (spec : RelationGraph (Membership ctx) (fun x y => s.app f x = y) graph) :
    graph = applicationGraph ctx f :=
  set_extensional ctx setGraph (applicationGraph_set ctx f)
    (fun p => (spec p).trans (applicationGraph_spec ctx f p).symm)

theorem applicationGraph_injective (ctx : BooleanContext s) {f g : A}
    (same : applicationGraph ctx f = applicationGraph ctx g) : f = g := by
  apply Splitting.extensional ctx.laws
  intro x
  have value : At (Membership ctx) (applicationGraph ctx f) x (s.app f x) :=
    ((applicationGraph_spec ctx f).value (applicative_model ctx).pairing).mpr rfl
  rw [same] at value
  exact (((applicationGraph_spec ctx g).value (applicative_model ctx).pairing).mp value).symm

/-- Two singleton operations on an individual, with their honest type gap. -/
def DoubleSingleton (E : A → A → Prop) (x u : A) : Prop :=
  ∃middle, Pair E x x middle ∧ Pair E middle middle u

theorem doubleSingleton_defined {E : A → A → Prop} :
    NF.Definable E (Fin.cases 1 (fun _ : Fin 1 => 3))
      (fun args => DoubleSingleton E (args 0) (args 1)) := by
  let types : Fin 3 → Int := Fin.cases 2 (Fin.cases 1 (fun _ => 3))
  have first : NF.Definable E types (fun args => Pair E (args 1) (args 1) (args 0)) :=
    NF.Definable.pair 1 1 0 rfl rfl
  have second : NF.Definable E types (fun args => Pair E (args 0) (args 0) (args 2)) :=
    NF.Definable.pair 0 0 2 rfl rfl
  exact (first.and second).ex_first

omit [Nonempty A] in
theorem doubleSingleton_iff (ctx : BooleanContext s) (x u : A) :
    DoubleSingleton (Membership ctx) x u ↔
      u = (applicative_model ctx).singleton ((applicative_model ctx).singleton x) := by
  let model := applicative_model ctx
  constructor
  · rintro ⟨middle,first,second⟩
    have same := model.pair_unique first (model.singleton_spec x)
    rw [same] at second
    exact model.pair_unique second (model.singleton_spec (model.singleton x))
  · rintro rfl
    exact ⟨model.singleton x,model.singleton_spec x,model.singleton_spec (model.singleton x)⟩

/-- The graph pairing a double singleton with its object's application graph
is itself an internal Boolean set. -/
theorem injectionGraph_exists (ctx : BooleanContext s) :
    ∃graph, IsSet ctx graph ∧ RelationGraph (Membership ctx)
      (fun u g => ∃f, DoubleSingleton (Membership ctx) f u ∧ g = applicationGraph ctx f) graph := by
  let outer : Nat → Int := fun _ => 0
  let memberTypes := pushValue outer 5
  let functionTypes := pushValue memberTypes 1
  let types := pushValue functionTypes 3
  let u : Expression s types 3 := Expression.varAt 0 3 rfl
  let f : Expression s types 1 := Expression.varAt 1 1 rfl
  let p : Expression s types 5 := Expression.varAt 2 5 rfl
  obtain ⟨g,sets,graphs⟩ := applicationGraph_expression ctx f
  have single := ExpressionSubstitution.of_definable ctx (doubleSingleton_defined (E := Membership ctx))
    (Fin.cases f (fun _ : Fin 1 => u))
  have pairDefined : NF.Definable (Membership ctx)
      (Fin.cases 3 (Fin.cases 3 (fun _ : Fin 1 => 5)))
      (fun args => OrderedPair (Membership ctx) (args 0) (args 1) (args 2)) :=
    NF.Definable.orderedPair 0 1 2 rfl rfl
  have pair := ExpressionSubstitution.of_definable ctx pairDefined
    (Fin.cases u (Fin.cases g (fun _ : Fin 1 => p)))
  obtain ⟨expr,setGraph,correct⟩ := representable_sets ctx (level := 5) (single.and pair).ex.ex
  let env : Nat → A := fun _ => ctx.tester.truth
  refine ⟨expr.eval env,setGraph env,?_⟩
  intro point
  apply (correct env point).trans
  constructor
  · rintro ⟨function,input,singleton,pairValue⟩
    have same := applicationGraph_unique ctx (sets _) (graphs
      (pushValue (pushValue (pushValue env point) function) input))
    change g.eval (pushValue (pushValue (pushValue env point) function) input) =
      applicationGraph ctx function at same
    exact ⟨input,applicationGraph ctx function,⟨function,singleton,rfl⟩,same ▸ pairValue⟩
  · rintro ⟨input,graph,⟨function,singleton,rfl⟩,pairValue⟩
    refine ⟨function,input,singleton,?_⟩
    have same := applicationGraph_unique ctx (sets _) (graphs
      (pushValue (pushValue (pushValue env point) function) input))
    change g.eval (pushValue (pushValue (pushValue env point) function) input) =
      applicationGraph ctx function at same
    change OrderedPair (Membership ctx) input
      (g.eval (pushValue (pushValue (pushValue env point) function) input)) point
    exact same.symm ▸ pairValue

/-- Every application graph belongs to the third Boolean powerset of the
universal set. The first two powerset levels contain its Kuratowski pairs. -/
theorem applicationGraph_bounded (ctx : BooleanContext s) {universalSet : A}
    (universal : ∀x, Membership ctx x universalSet) (f : A) :
    Membership ctx (applicationGraph ctx f)
      ((applicative_model ctx).powerset ((applicative_model ctx).powerset
        ((applicative_model ctx).powerset universalSet))) := by
  let model := applicative_model ctx
  have pairMember {x y pair : A} (spec : Pair (Membership ctx) x y pair) :
      Membership ctx pair (model.powerset universalSet) :=
    (model.powerset_spec _ _).mpr ⟨model.pair_set spec,fun z _ => universal z⟩
  have orderedMember {x y pair : A} (spec : OrderedPair (Membership ctx) x y pair) :
      Membership ctx pair (model.powerset (model.powerset universalSet)) := by
    apply (model.powerset_spec _ _).mpr
    refine ⟨model.orderedPair_set spec,?_⟩
    obtain ⟨aa,ab,first,second,pair⟩ := spec
    intro z member
    rcases (pair z).mp member with same | same
    · exact same ▸ pairMember first
    · exact same ▸ pairMember second
  apply (model.powerset_spec _ _).mpr
  refine ⟨applicationGraph_set ctx f,?_⟩
  intro point member
  obtain ⟨x,y,_,pair⟩ := (applicationGraph_spec ctx f point).mp member
  exact orderedMember pair

/-- The complete application graph is an internal injective code for each
object, after the domain is raised by two singleton operations. -/
theorem doubleSingleton_function_bound (ctx : BooleanContext s) {universalSet : A}
    (universal : ∀x, Membership ctx x universalSet) :
    Injects (Membership ctx)
      ((applicative_model ctx).singletons ((applicative_model ctx).singletons universalSet))
      ((applicative_model ctx).powerset ((applicative_model ctx).powerset
        ((applicative_model ctx).powerset universalSet))) := by
  let model := applicative_model ctx
  let domain := model.singletons (model.singletons universalSet)
  have member_iff (u : A) : Membership ctx u domain ↔
      ∃f, DoubleSingleton (Membership ctx) f u := by
    constructor
    · intro member
      obtain ⟨middle,member,single⟩ := (model.singletons_spec _ u).mp member
      obtain ⟨f,_,first⟩ := (model.singletons_spec _ middle).mp member
      exact ⟨f,middle,first,single⟩
    · rintro ⟨f,middle,first,single⟩
      exact (model.singletons_spec _ _).mpr
        ⟨middle,(model.singletons_spec _ _).mpr ⟨f,universal f,first⟩,single⟩
  obtain ⟨graph,_,spec⟩ := injectionGraph_exists ctx
  refine ⟨graph,?_,?_,?_⟩
  · apply spec.functionOn model.pairing
    · intro u member
      obtain ⟨f,single⟩ := (member_iff u).mp member
      exact ⟨applicationGraph ctx f,f,single,rfl⟩
    · rintro u g h ⟨f,singleF,rfl⟩ ⟨f',singleF',rfl⟩
      have doubleSame := ((doubleSingleton_iff ctx f u).mp singleF).symm.trans
        ((doubleSingleton_iff ctx f' u).mp singleF')
      have same : f = f' := model.singleton_injective (model.singleton_injective doubleSame)
      exact congrArg (applicationGraph ctx) same
    · rintro u _ ⟨f,single,_⟩
      exact (member_iff u).mpr ⟨f,single⟩
  · intro u g value
    obtain ⟨f,_,rfl⟩ := (spec.value model.pairing).mp value
    exact applicationGraph_bounded ctx universal f
  · intro u v g first second
    obtain ⟨f,singleF,sameF⟩ := (spec.value model.pairing).mp first
    obtain ⟨f',singleF',sameF'⟩ := (spec.value model.pairing).mp second
    have same : f = f' := applicationGraph_injective ctx (sameF.symm.trans sameF')
    exact ((doubleSingleton_iff ctx f u).mp singleF).trans
      (same ▸ ((doubleSingleton_iff ctx f' v).mp singleF').symm)

end OpenTuring.Theory.NFU.FunctionModel
