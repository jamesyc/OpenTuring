module
public import OpenTuring.SetTheory.Forcing.NameQuotient

public section
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order : V}

private def Distinguishes (Q order x y q : V) : Prop :=
  ∃ a : V, ForcesMember Q order q a x ∧ ∀ t ∈ Q, (Refines order) t q → ¬ForcesMember Q order t a y

private def differenceDef : SetTheorySemisentence 5 :=
  “Q order x y q. ∃ a, !forcesMemberDef Q order q a x ∧ ∀ t ∈ Q,
    (∃ e ∈ order, !kpair.dfn e t q) → ¬!forcesMemberDef Q order t a y”

private theorem difference_defines : Defined (fun v : Fin 5 → V => Distinguishes (v 0) (v 1) (v 2) (v 3) (v 4)) differenceDef :=
  .mk fun v => by simp [Distinguishes,Refines,differenceDef,kpair.defined.iff,forcesMember_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem difference_test (Q order x y : V) :
    ℒₛₑₜ-predicate[V] (fun q => Distinguishes Q order x y q ∨ Distinguishes Q order y x q) := by
  have d (a b : V) : ℒₛₑₜ-predicate[V] (Distinguishes Q order a b) :=
    Definable.substitution difference_defines.to_definable
      (f := ![fun _ => Q,fun _ => order,fun _ => a,fun _ => b,fun e : Fin 1 → V => e 0]) (by
        intro i
        have cases : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
        rcases cases i with rfl | rfl | rfl | rfl | rfl <;> first | exact DefinableFunction.const _ | exact DefinableFunction.projection _)
  exact (d x y).or (d y x)

variable (refl : ∀ p ∈ Q, (Refines order) p p)
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, (Refines order) a b → (Refines order) b c → (Refines order) a c)

include refl trans in
private theorem difference_of_missing_match {x y p : V}
    (missing : ¬MatchChildren Q order (fun a b t => ForcesEqual Q order t a b) x y p) :
    ∃ q ∈ Q, (Refines order) q p ∧ Distinguishes Q order x y q := by
  classical
  by_contra absent
  apply missing
  intro a u entry q hq qp qu
  by_contra mismatch
  apply absent
  refine ⟨q,hq,qp,a,⟨hq,fun t ht tq => ?_⟩,fun t ht tq member => ?_⟩
  · exact ⟨t,ht,refl t ht,a,u,entry,trans t ht q hq u entry.1 tq qu,force_equal_refl refl a ht⟩
  · obtain ⟨s,hs,st,b,v,child,sv,eq⟩ := member.2 t ht (refl t ht)
    exact mismatch ⟨s,hs,trans s hs t ht q hq st tq,b,v,child,sv,eq⟩

include refl trans in
private theorem difference_of_unequal {x y p : V} (hp : p ∈ Q) (unequal : ¬ForcesEqual Q order p x y) :
    ∃ q ∈ Q, (Refines order) q p ∧ (Distinguishes Q order x y q ∨ Distinguishes Q order y x q) := by
  classical
  by_cases forward : MatchChildren Q order (fun a b t => ForcesEqual Q order t a b) x y p
  · have back : ¬MatchChildren Q order (fun b a t => ForcesEqual Q order t b a) y x p := by
      intro available
      apply unequal (force_equal_iff.mpr ⟨hp,forward,?_⟩)
      intro b v child q hq qp qv
      obtain ⟨t,ht,tq,a,u,entry,tu,ba⟩ := available b v child q hq qp qv
      exact ⟨t,ht,tq,a,u,entry,tu,force_equal_symm ba⟩
    obtain ⟨q,hq,qp,law⟩ := difference_of_missing_match refl trans back
    exact ⟨q,hq,qp,.inr law⟩
  · obtain ⟨q,hq,qp,law⟩ := difference_of_missing_match refl trans forward
    exact ⟨q,hq,qp,.inl law⟩

variable (G : GroundGeneric Q (Refines order))
include refl trans in
/-- Failure of generic equality produces a name that belongs to
exactly one side. The distinguishing refinement is obtained inside the
generic filter by meeting a definable dense set. -/
theorem generic_extensional {x y : V}
    (same : ∀ z, GenericMember G z x ↔ GenericMember G z y) : GenericEqual G x y := by
  classical
  by_contra different
  have orderDef : ℒₛₑₜ-relation[V] (Refines order) := by unfold Refines; definability
  have tested : ℒₛₑₜ-predicate[V] (fun p => ForcesEqual Q order p x y) :=
    DefinableRel₃.comp (P := fun a b t : V => ForcesEqual Q order t a b)
      (hP := force_rel Q order) (DefinableFunction.const x) (DefinableFunction.const y) (DefinableFunction.projection 0)
  obtain ⟨p,hp,decision⟩ := G.decides orderDef refl _ tested
  have negative := decision.resolve_left fun hit => different ⟨p,hp,hit⟩
  obtain ⟨q,hq,split⟩ := G.meets_below orderDef refl _ (difference_test Q order x y) hp
    (fun r hr rp => difference_of_unequal refl trans hr (negative r hr rp)) trans
  have rules {a b : V} (h : Distinguishes Q order a b q) (all : ∀ t, GenericMember G t a → GenericMember G t b) : False := by
    obtain ⟨t,yes,no⟩ := h
    obtain ⟨s,hs,other⟩ := all t ⟨q,hq,yes⟩
    obtain ⟨r,hr,rq,rs⟩ := G.directed hq hs
    have inR := G.condition r hr
    exact no r inR rq (force_member_mono trans inR rs other)
  exact split.elim (fun h => rules h (fun t => (same t).mp)) (fun h => rules h (fun t => (same t).mpr))

end OpenTuring.SetTheory.Forcing
