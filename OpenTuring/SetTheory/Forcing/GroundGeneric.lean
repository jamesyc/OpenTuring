module
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import Mathlib.Order.Ideal

public section
namespace OpenTuring.SetTheory.Forcing

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Stronger conditions come first in R. Genericity is over the sets
of the given ground model and can be applied to predicates by Separation. -/
structure GroundGeneric (Q : V) (R : V → V → Prop) where
  holds : V → Prop
  condition : ∀ p, holds p → p ∈ Q
  inhabited : ∃ p, holds p
  weakens : ∀ {p q}, holds p → q ∈ Q → R p q → holds q
  directed : ∀ {p q}, holds p → holds q → ∃ r, holds r ∧ R r p ∧ R r q
  meets : ∀ d : V, d ⊆ Q → (∀ p ∈ Q, ∃ q ∈ d, R q p) → ∃ p ∈ d, holds p

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem ground_generic_exists [Countable V] {Q p : V} {R : V → V → Prop}
    (hp : p ∈ Q) (refl : ∀ q ∈ Q, R q q)
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, R a b → R b c → R a c) :
    ∃ G : GroundGeneric Q R, G.holds p := by
  classical
  let Cond := {q : V // q ∈ Q}
  letI : Preorder Cond :=
    { le := fun a b => R b.val a.val
      le_refl := fun a => refl a.val a.property
      le_trans := fun a b c ab bc => trans c.val c.property b.val b.property a.val a.property bc ab }
  let Dense := {d : V // d ⊆ Q ∧ ∀ p ∈ Q, ∃ q ∈ d, R q p}
  letI : Encodable Dense := Encodable.ofCountable Dense
  let family (d : Dense) : Order.Cofinal Cond :=
    { carrier := {a : Cond | a.val ∈ d.val}
      isCofinal := fun a => by
        obtain ⟨q,hq,qa⟩ := d.property.2 a.val a.property
        exact ⟨⟨q,d.property.1 q hq⟩,hq,qa⟩ }
  let initial : Cond := ⟨p,hp⟩
  let I := Order.idealOfCofinals initial family
  let holds (q : V) := ∃ h : q ∈ Q, (⟨q,h⟩ : Cond) ∈ I
  have first : holds p := ⟨hp,Order.mem_idealOfCofinals initial family⟩
  refine ⟨⟨holds,fun _ h => h.choose,⟨p,first⟩,?_,?_,?_⟩,first⟩
  · rintro a b ⟨ha,mem⟩ hb ab
    exact ⟨hb,I.lower ab mem⟩
  · rintro a b ⟨ha,ma⟩ ⟨hb,mb⟩
    obtain ⟨c,mc,ac,bc⟩ := I.directed _ ma _ mb
    exact ⟨c.val,⟨c.property,mc⟩,ac,bc⟩
  · intro d sub dense
    let t : Dense := ⟨d,sub,dense⟩
    obtain ⟨q,hq,mem⟩ := Order.cofinal_meets_idealOfCofinals initial family t
    exact ⟨q.val,hq,q.property,mem⟩

theorem GroundGeneric.meets_predicate {Q : V} {R : V → V → Prop} (G : GroundGeneric Q R)
    (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) (dense : ∀ p ∈ Q, ∃ q ∈ Q, R q p ∧ P q) :
    ∃ p, G.holds p ∧ P p := by
  let d := sep Q P defined
  have entry {q : V} : q ∈ d ↔ q ∈ Q ∧ P q := mem_sep_iff
  obtain ⟨q,hq,mem⟩ := G.meets d (fun _ h => (entry.mp h).1) fun p hp => by
    obtain ⟨q,hq,refines,yes⟩ := dense p hp
    exact ⟨q,entry.mpr ⟨hq,yes⟩,refines⟩
  exact ⟨q,mem,(entry.mp hq).2⟩

theorem GroundGeneric.decides {Q : V} {R : V → V → Prop} (G : GroundGeneric Q R) (defR : ℒₛₑₜ-relation[V] R)
    (refl : ∀ p ∈ Q, R p p) (P : V → Prop) (defP : ℒₛₑₜ-predicate[V] P) :
    ∃ p, G.holds p ∧ (P p ∨ ∀ q ∈ Q, R q p → ¬P q) := by
  let decides (p : V) := P p ∨ ∀ q ∈ Q, R q p → ¬P q
  have defined : ℒₛₑₜ-predicate[V] decides := by unfold decides; definability
  apply G.meets_predicate decides defined
  intro p hp
  by_cases existsBelow : ∃ q ∈ Q, R q p ∧ P q
  · obtain ⟨q,hq,qp,hit⟩ := existsBelow
    exact ⟨q,hq,qp,.inl hit⟩
  · exact ⟨p,hp,refl p hp,.inr fun q hq qp hit => existsBelow ⟨q,hq,qp,hit⟩⟩

theorem GroundGeneric.meets_below {Q : V} {R : V → V → Prop} (G : GroundGeneric Q R) (defR : ℒₛₑₜ-relation[V] R)
    (refl : ∀ p ∈ Q, R p p) (P : V → Prop) (defP : ℒₛₑₜ-predicate[V] P) {p : V} (hp : G.holds p)
    (dense : ∀ q ∈ Q, R q p → ∃ r ∈ Q, R r q ∧ P r)
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, R a b → R b c → R a c) :
    ∃ q, G.holds q ∧ P q := by
  obtain ⟨q,hq,decides⟩ := G.decides defR refl P defP
  rcases decides with yes | no
  · exact ⟨q,hq,yes⟩
  · obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
    obtain ⟨s,hs,sr,hit⟩ := dense r (G.condition _ hr) rp
    exact (no s hs (trans s hs r (G.condition _ hr) q (G.condition _ hq) sr rq) hit).elim

end OpenTuring.SetTheory.Forcing
