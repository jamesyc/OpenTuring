module
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Graphs
public import OpenTuring.Theory.NFU.ExpressionSubstitution
public import OpenTuring.SetTheory.Applicative.RepresentedSets
public import OpenTuring.Calculus.Applicative.Readback
public import OpenTuring.SetTheory.Cantorian.Basic

/-! The actual set graph extracted from a successful local readback witness.
The graph comprehension keeps the three reads of the same argument at
independent relative levels. Its edges are subsequently proved to be exactly
the canonical singleton edges; an external class function is not substituted
for the required internal set graph.
-/
@[expose] public section

namespace OpenTuring.Theory.NFU.ReadbackGraph
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Logic.Membership (pushValue)

variable {A : Type u} {s : Signature A} [Nonempty A]

/-- A pair whose second coordinate is the singleton of the displayed object. -/
def SingletonEdge (E : A → A → Prop) (a b p : A) : Prop :=
  ∃singleton, Pair E b b singleton ∧ OrderedPair E a singleton p

theorem edge_definable {E : A → A → Prop} :
    NF.Definable E (Fin.cases 1 (Fin.cases 0 (fun _ : Fin 1 => 3)))
      (fun args => SingletonEdge E (args 0) (args 1) (args 2)) := by
  let types : Fin 4 → Int := Fin.cases 1 (Fin.cases 1 (Fin.cases 0 (fun _ => 3)))
  have single : NF.Definable E types (fun args => Pair E (args 2) (args 2) (args 0)) :=
    NF.Definable.pair 2 2 0 rfl rfl
  have pair : NF.Definable E types (fun args => OrderedPair E (args 1) (args 0) (args 3)) :=
    NF.Definable.orderedPair 1 0 3 rfl rfl
  exact (single.and pair).ex_first

def First (s : Signature A) (w q c : A) : A :=
  s.app (s.app (s.app w (s.app (headerCode s) c)) q) q

def Second (s : Signature A) (selector q t : A) : A :=
  s.app (s.app (s.app selector t) q) q

/-- This is the explicit stratified graph comprehension of the CS argument. -/
theorem graph_exists (ctx : BooleanContext s) (selector w q : A) :
    ∃graph, IsSet ctx graph ∧ ∀p, Membership ctx p graph ↔
      ∃t c, (∀y, s.app c y = t) ∧
        SingletonEdge (Membership ctx) (First s w q c) (Second s selector q t) p := by
  let outer : Nat → Int := fun _ => 0
  let baseTypes := pushValue outer 3
  let firstTypes := pushValue baseTypes 2
  let types := pushValue firstTypes 3
  let c : Expression s types 3 := Expression.varAt 0 3 rfl
  let t : Expression s types 2 := Expression.varAt 1 2 rfl
  let p : Expression s types 3 := Expression.varAt 2 3 rfl
  let first : Expression s types 1 :=
    (((Expression.constant 4 w).app ((Expression.constant 4 (headerCode s)).app c)).app
      (Expression.constant 2 q)).app (Expression.constant 1 q)
  let second : Expression s types 0 :=
    (((Expression.constant 3 selector).app t).app (Expression.constant 1 q)).app
      (Expression.constant 0 q)
  have edge := ExpressionSubstitution.of_definable ctx (edge_definable (E := Membership ctx))
    (Fin.cases first (Fin.cases second (fun _ : Fin 1 => p)))
  let y : Expression s (pushValue types 2) 2 := Expression.varAt 0 2 rfl
  have constant := (BooleanContext.Representable.equality (ctx := ctx)
    ((c.weaken 2).app y) (t.weaken 2)).all
  have predicate := (constant.and edge).ex.ex
  obtain ⟨expr,sets,correct⟩ := representable_sets ctx (level := 3) predicate
  let env : Nat → A := fun _ => ctx.tester.truth
  refine ⟨expr.eval env,sets env,?_⟩
  intro object
  apply (correct env object).trans
  apply exists_congr
  intro argument
  apply exists_congr
  intro function
  constructor
  · rintro ⟨constantValue,edgeValue⟩
    refine ⟨?_,?_⟩
    · intro input
      have value := constantValue input
      simp only [Expression.eval_app,Expression.eval_weaken] at value
      exact value
    · exact edgeValue
  · rintro ⟨constantValue,edgeValue⟩
    refine ⟨?_,?_⟩
    · intro input
      simp only [Expression.eval_app,Expression.eval_weaken]
      exact constantValue input
    · exact edgeValue

/-- A readback witness and the proved double-constant range identify every
edge of the constructed graph as a canonical singleton edge. -/
theorem canonical_graph (ctx : BooleanContext s) (domain selector w q : A)
    (range : ∀t, ∃b, Membership ctx b domain ∧ s.app selector t = K s (K s b))
    (onto : ∀b, Membership ctx b domain → ∃t, s.app selector t = K s (K s b))
    (read : ∀t, s.app w (header s t) = s.app selector t) :
    ∃graph, IsSet ctx graph ∧ SingletonGraph (Membership ctx) domain graph := by
  obtain ⟨graph,setGraph,spec⟩ := graph_exists ctx selector w q
  refine ⟨graph,setGraph,?_⟩
  intro p
  rw [spec]
  constructor
  · rintro ⟨t,c,constant,edge⟩
    have cEq : c = K s t := by
      apply Splitting.extensional ctx.laws
      intro x
      exact (constant x).trans (ctx.laws.k t x).symm
    obtain ⟨b,member,value⟩ := range t
    have first : First s w q c = b := by
      unfold First
      rw [cEq]
      change s.app (s.app (s.app w (header s t)) q) q = b
      rw [read,value,ctx.laws.k,ctx.laws.k]
    have second : Second s selector q t = b := by
      unfold Second
      rw [value,ctx.laws.k,ctx.laws.k]
    rw [first,second] at edge
    exact ⟨b,member,edge⟩
  · rintro ⟨b,member,single,singleton,pair⟩
    obtain ⟨t,value⟩ := onto b member
    refine ⟨t,K s t,fun y => ctx.laws.k t y,?_⟩
    have first : First s w q (K s t) = b := by
      change s.app (s.app (s.app w (header s t)) q) q = b
      rw [read,value,ctx.laws.k,ctx.laws.k]
    have second : Second s selector q t = b := by
      unfold Second
      rw [value,ctx.laws.k,ctx.laws.k]
    rw [first,second]
    exact ⟨single,singleton,pair⟩

end OpenTuring.Theory.NFU.ReadbackGraph
