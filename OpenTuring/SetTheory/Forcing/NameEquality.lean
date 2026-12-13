module
public import OpenTuring.SetTheory.Forcing.Names
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import Foundation.FirstOrder.SetTheory.TransitiveClosure

public section
namespace OpenTuring.SetTheory.Forcing

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs (pair_components_in)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem match_in {S Q order x y p : V} {R T : V → V → V → Prop} (trans : IsTransitive S)
    (hx : x ∈ S) (hy : y ∈ S) (imp : ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ Q, R a b t → T a b t)
    (h : MatchChildren Q order R x y p) : MatchChildren Q order T x y p := by
  intro a u au q hq qp qu
  obtain ⟨t,ht,tq,b,v,bv,tv,matched⟩ := h a u au q hq qp qu
  have ha := (pair_components_in trans (trans.transitive x hx _ au.2)).1
  have hb := (pair_components_in trans (trans.transitive y hy _ bv.2)).1
  exact ⟨t,ht,tq,b,v,bv,tv,imp a ha b hb t ht matched⟩

theorem EqualityStep.restrict_to_transitive {S Q order x y p : V} {R T : V → V → V → Prop} (trans : IsTransitive S)
    (hx : x ∈ S) (hy : y ∈ S) (imp : ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ Q, R a b t → T a b t)
    (h : EqualityStep Q order R x y p) : EqualityStep Q order T x y p :=
  ⟨match_in trans hx hy imp h.1,match_in trans hy hx (fun b hb a ha => imp a ha b hb) h.2⟩

/-- A definable comparison closed under child matching gives forced
equality. Restricting to the transitive closure of the two names makes
the coinduction certificate a set of the ground model. -/
theorem equal_of_coinduction {Q order : V} (R : V → V → V → Prop)
    (defined : ℒₛₑₜ-relation₃[V] R) (post : ∀ x y p, R x y p → p ∈ Q → EqualityStep Q order R x y p)
    {x y p : V} (initial : R x y p) (hp : p ∈ Q) : ForcesEqual Q order p x y := by
  let S := TransitiveClosure.transClosure ({x,y} : V)
  have trans : IsTransitive S := TransitiveClosure.isTransitive_transClosure
  have hx : x ∈ S := TransitiveClosure.self_subset_transClosure _ (by simp)
  have hy : y ∈ S := TransitiveClosure.self_subset_transClosure _ (by simp)
  let D := (S ×ˢ S) ×ˢ Q
  let test (z : V) := R (kpair.π₁ (kpair.π₁ z)) (kpair.π₂ (kpair.π₁ z)) (kpair.π₂ z)
  have criterion : ℒₛₑₜ-predicate[V] test := by unfold test; definability
  let witness := sep D test criterion
  have records (a b t : V) : PairEntry witness a b t ↔ a ∈ S ∧ b ∈ S ∧ t ∈ Q ∧ R a b t := by
    simp only [PairEntry,witness,mem_sep_iff,D,kpair_mem_iff,test,kpair.π₁_kpair,kpair.π₂_kpair,and_assoc]
  refine ⟨witness,(records x y p).mpr ⟨hx,hy,hp,initial⟩,fun a b t entry => ?_⟩
  obtain ⟨ha,hb,ht,old⟩ := (records a b t).mp entry
  exact ⟨ht,EqualityStep.restrict_to_transitive trans ha hb (fun _ h₁ _ h₂ _ h₃ h => (records _ _ _).mpr ⟨h₁,h₂,h₃,h⟩) (post a b t old ht)⟩

theorem equal_step {Q order x y p : V} (h : ForcesEqual Q order p x y) :
    p ∈ Q ∧ EqualityStep Q order (fun a b t => ForcesEqual Q order t a b) x y p := by
  obtain ⟨R,hit,certificate⟩ := h
  obtain ⟨hp,matchLaw⟩ := certificate x y p hit
  exact ⟨hp,EqualityStep.mono (fun a b t cmp => ⟨R,cmp,certificate⟩) matchLaw⟩

theorem force_rel (Q order : V) :
    ℒₛₑₜ-relation₃[V] (fun x y p => ForcesEqual Q order p x y) := by
  exact Definable.substitution forcesEqual_defines.to_definable
    (f := ![fun _ => Q,fun _ => order,fun e : Fin 3 → V => e 2,fun e => e 0,fun e => e 1]) (by
      intro i
      have cases : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
      rcases cases i with rfl | rfl | rfl | rfl | rfl <;> first | exact DefinableFunction.const _ | exact DefinableFunction.projection _)

theorem force_equal_iff {Q order x y p : V} : ForcesEqual Q order p x y ↔ p ∈ Q ∧
    EqualityStep Q order (fun a b t => ForcesEqual Q order t a b) x y p := by
  refine ⟨equal_step,fun ⟨hp,law⟩ => ?_⟩
  let R (a b t : V) := ForcesEqual Q order t a b ∨ (a = x ∧ b = y ∧ t = p)
  have defined : ℒₛₑₜ-relation₃[V] R := by
    have := force_rel Q order
    unfold R
    definability
  apply equal_of_coinduction R defined _ (.inr ⟨rfl,rfl,rfl⟩) hp
  intro a b t hit _
  apply EqualityStep.mono (fun a b t h => Or.inl h : ∀ a b t, ForcesEqual Q order t a b → R a b t)
  rcases hit with before | ⟨rfl,rfl,rfl⟩
  · exact (equal_step before).2
  · exact law

private theorem match_refines {Q order x y p q : V} {R : V → V → V → Prop}
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
    (hp : p ∈ Q) (hq : q ∈ Q) (qp : Refines order q p) (h : MatchChildren Q order R x y p) :
    MatchChildren Q order R x y q :=
  fun a u au t ht tq tu => h a u au t ht (trans _ ht _ hq _ hp tq qp) tu

theorem force_equal_mono {Q order x y p q : V}
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
    (hq : q ∈ Q) (qp : Refines order q p) (h : ForcesEqual Q order p x y) : ForcesEqual Q order q x y := by
  obtain ⟨hp,forward,backward⟩ := equal_step h
  exact force_equal_iff.mpr ⟨hq,match_refines trans hp hq qp forward,match_refines trans hp hq qp backward⟩

theorem force_member_mono {Q order x y p q : V}
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
    (hq : q ∈ Q) (qp : Refines order q p) (h : ForcesMember Q order p x y) : ForcesMember Q order q x y :=
  ⟨hq,fun t ht tq => h.2 t ht (trans t ht q hq p h.1 tq qp)⟩

theorem force_equal_refl {Q order : V} (refl : ∀ p ∈ Q, Refines order p p) (x : V) {p : V} (hp : p ∈ Q) :
    ForcesEqual Q order p x x := by
  let R (a b _ : V) := a = b
  apply equal_of_coinduction R (by unfold R; definability) _ rfl hp
  rintro a b p (same : a = b) inside
  subst b
  have matchLaw : MatchChildren Q order R a a p :=
    fun u v entry q hq _ qv => ⟨q,hq,refl q hq,u,v,entry,qv,rfl⟩
  exact ⟨matchLaw,fun u v entry q hq _ qv => ⟨q,hq,refl q hq,u,v,entry,qv,rfl⟩⟩

theorem force_equal_symm {Q order p x y : V} (hit : ForcesEqual Q order p x y) : ForcesEqual Q order p y x := by
  let R (a b t : V) := ForcesEqual Q order t b a
  have d : ℒₛₑₜ-relation₃[V] R := (force_rel Q order).retraction ![1,0,2]
  apply equal_of_coinduction R d _ hit (equal_step hit).1
  intro a b t h _
  obtain ⟨_,fw,bw⟩ := equal_step h
  exact ⟨bw,fw⟩

theorem force_equal_trans {Q order p x y z : V}
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
    (xy : ForcesEqual Q order p x y) (yz : ForcesEqual Q order p y z) : ForcesEqual Q order p x z := by
  let R (a c t : V) := ∃ b : V, ForcesEqual Q order t a b ∧ ForcesEqual Q order t b c
  have d : ℒₛₑₜ-relation₃[V] R := Definable.exs (R := fun e b =>
    ForcesEqual Q order (e 2) (e 0) b ∧ ForcesEqual Q order (e 2) b (e 1))
    (((force_rel Q order).retraction ![1,0,3]).and ((force_rel Q order).retraction ![0,2,3]))
  have forward {a b c t : V} (ab : ForcesEqual Q order t a b) (bc : ForcesEqual Q order t b c) :
      MatchChildren Q order R a c t := by
    intro a' u entry q hq qt qu
    obtain ⟨r,hr,rq,b',v,atB,rv,first⟩ := (equal_step ab).2.1 a' u entry q hq qt qu
    have rt := trans r hr q hq t (equal_step ab).1 rq qt
    obtain ⟨s,hs,sr,c',w,atC,sw,second⟩ := (equal_step bc).2.1 b' v atB r hr rt rv
    exact ⟨s,hs,trans s hs r hr q hq sr rq,c',w,atC,sw,b',force_equal_mono trans hs sr first,second⟩
  apply equal_of_coinduction R d _ ⟨y,xy,yz⟩ (equal_step xy).1
  intro a c t hit _
  obtain ⟨b,ab,bc⟩ := hit
  refine ⟨forward ab bc,?_⟩
  have back := forward (force_equal_symm bc) (force_equal_symm ab)
  intro c' w entry q hq qt qw
  obtain ⟨s,hs,sq,a',u,atA,su,b',cb,ba⟩ := back c' w entry q hq qt qw
  exact ⟨s,hs,sq,a',u,atA,su,b',force_equal_symm ba,force_equal_symm cb⟩

end OpenTuring.SetTheory.Forcing
