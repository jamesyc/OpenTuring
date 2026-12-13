module
public import OpenTuring.SetTheory.Forcing.NameEquality
public import OpenTuring.SetTheory.Forcing.GroundTruth

public section
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order : V}

def nameLanguage : AtomicLanguage := ⟨forcesEqualDef,forcesMemberDef⟩

private theorem eqn_eval (Q order p x y : V) :
    nameLanguage.eqn.Evalb ![Q,order,p,x,y] ↔ ForcesEqual Q order p x y :=
  forcesEqual_defines.iff ![Q,order,p,x,y]

private theorem mem_eval (Q order p x y : V) :
    nameLanguage.mem.Evalb ![Q,order,p,x,y] ↔ ForcesMember Q order p x y :=
  forcesMember_defines.iff ![Q,order,p,x,y]

attribute [local irreducible] ForcesEqual nameLanguage

variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)

include trans in
theorem name_language_monotone : ∀ A ∈ ([nameLanguage.eqn,nameLanguage.mem] : List _), ∀ p ∈ Q, ∀ q ∈ Q,
    Refines order q p → ∀ x y, A.Evalb ![Q,order,p,x,y] → A.Evalb ![Q,order,q,x,y] := by
  intro A member p hp q hq qp x y before
  rcases List.mem_cons.mp member with rfl | tail
  · exact (eqn_eval Q order q x y).mpr (force_equal_mono trans hq qp ((eqn_eval Q order p x y).mp before))
  · obtain rfl := List.mem_singleton.mp tail
    exact (mem_eval Q order q x y).mpr (force_member_mono trans hq qp ((mem_eval Q order p x y).mp before))

variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)

@[expose] def GenericEqual (x y : V) : Prop := ∃ p, G.holds p ∧ ForcesEqual Q order p x y

@[expose] def GenericMember (x y : V) : Prop := ∃ p, G.holds p ∧ ForcesMember Q order p x y

include trans in
theorem generic_equal_trans {x y z : V} (xy : GenericEqual G x y) (yz : GenericEqual G y z) :
    GenericEqual G x z := by
  obtain ⟨p,hp,h⟩ := xy
  obtain ⟨q,hq,h'⟩ := yz
  obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
  have inside := G.condition r hr
  exact ⟨r,hr,force_equal_trans trans (force_equal_mono trans inside rp h) (force_equal_mono trans inside rq h')⟩

theorem generic_equal_symm {x y : V} (xy : GenericEqual G x y) : GenericEqual G y x := by
  obtain ⟨p,hp,eq⟩ := xy
  exact ⟨p,hp,force_equal_symm eq⟩

include refl in
theorem generic_equal_refl (x : V) : GenericEqual G x x := by
  obtain ⟨p,hp⟩ := G.inhabited
  exact ⟨p,hp,force_equal_refl refl x (G.condition p hp)⟩

private def childSupportDef : SetTheorySemisentence 5 :=
  “Q order x y t. ∃ b v, (v ∈ Q ∧ ∃ e ∈ y, !kpair.dfn e b v) ∧
    (∃ e ∈ order, !kpair.dfn e t v) ∧ !forcesEqualDef Q order t x b”

private theorem childSupport_defines : Defined (fun e : Fin 5 → V =>
    ∃ b v, NameEntry (e 0) (e 3) b v ∧ Refines (e 1) (e 4) v ∧ ForcesEqual (e 0) (e 1) (e 4) (e 2) b) childSupportDef :=
  .mk fun e => by simp [childSupportDef,NameEntry,Refines,kpair.defined.iff,forcesEqual_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,and_assoc]

private theorem has_child_defined (Q order x y : V) : ℒₛₑₜ-predicate[V] (fun t =>
    ∃ b v, NameEntry Q y b v ∧ Refines order t v ∧ ForcesEqual Q order t x b) :=
  Definable.substitution childSupport_defines.to_definable
    (f := ![fun _ => Q,fun _ => order,fun _ => x,fun _ => y,fun e : Fin 1 → V => e 0]) (by
      intro i
      have cases : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
      rcases cases i with rfl | rfl | rfl | rfl | rfl <;> first | exact DefinableFunction.const _ | exact DefinableFunction.projection _)

include trans refl in
/-- Membership in the generic model is exactly an entry of a ground
name with a weight in the filter, up to generic equality of the child. -/
theorem generic_member_entries (x y : V) : GenericMember G x y ↔
    ∃ b v, NameEntry Q y b v ∧ G.holds v ∧ GenericEqual G x b := by
  constructor
  · rintro ⟨p,hp,forced⟩
    have dense := forced.2
    have defR : ℒₛₑₜ-relation[V] (Refines order) := by unfold Refines; definability
    obtain ⟨t,ht,b,v,entry,tv,eq⟩ := G.meets_below defR refl _ (has_child_defined Q order x y) hp dense trans
    exact ⟨b,v,entry,G.weakens ht entry.1 tv,t,ht,eq⟩
  · rintro ⟨b,v,entry,hv,p,hp,eq⟩
    obtain ⟨r,hr,rp,rv⟩ := G.directed hp hv
    have inR := G.condition r hr
    refine ⟨r,hr,inR,fun t ht tr => ⟨t,ht,refl t ht,b,v,entry,trans t ht r inR v entry.1 tr rv,?_⟩⟩
    exact force_equal_mono trans ht (trans t ht r inR p (G.condition p hp) tr rp) eq

include trans refl in
private theorem generic_member_right {x y z : V} (mem : GenericMember G x y) (eq : GenericEqual G y z) :
    GenericMember G x z := by
  obtain ⟨a,u,entry,hu,xa⟩ := (generic_member_entries trans G refl x y).mp mem
  obtain ⟨p,hp,yz⟩ := eq
  obtain ⟨r,hr,rp,ru⟩ := G.directed hp hu
  have defR : ℒₛₑₜ-relation[V] (Refines order) := by unfold Refines; definability
  have dense (q : V) (hq : q ∈ Q) (qr : Refines order q r) :=
    (equal_step yz).2.1 a u entry q hq (trans q hq r (G.condition r hr) p (G.condition p hp) qr rp)
      (trans q hq r (G.condition r hr) u entry.1 qr ru)
  obtain ⟨t,ht,b,v,child,tv,ab⟩ := G.meets_below defR refl _ (has_child_defined Q order a z) hr dense trans
  exact (generic_member_entries trans G refl x z).mpr
    ⟨b,v,child,G.weakens ht child.1 tv,generic_equal_trans trans G xa ⟨t,ht,ab⟩⟩

include trans refl in
private theorem generic_member_left {x y z : V} (xy : GenericEqual G x y) (hit : GenericMember G y z) :
    GenericMember G x z := by
  obtain ⟨a,u,entry,hu,ya⟩ := (generic_member_entries trans G refl y z).mp hit
  exact (generic_member_entries trans G refl x z).mpr ⟨a,u,entry,hu,generic_equal_trans trans G xy ya⟩

def nameSetoid : Setoid V where
  r := GenericEqual G
  iseqv := ⟨generic_equal_refl G refl,fun h => generic_equal_symm G h,fun h h' => generic_equal_trans trans G h h'⟩

def quotientMembership : Quotient (nameSetoid trans G refl) → Quotient (nameSetoid trans G refl) → Prop :=
  Quotient.lift₂ (GenericMember G) (by
    intro x y x' y' xx' yy'
    apply propext
    exact ⟨fun h => generic_member_right trans G refl (generic_member_left trans G refl (generic_equal_symm G xx') h) yy',
      fun h => generic_member_right trans G refl (generic_member_left trans G refl xx' h) (generic_equal_symm G yy')⟩)

theorem nameSetoid_rel_iff (x y : V) : (nameSetoid trans G refl).r x y ↔ GenericEqual G x y := Iff.rfl

theorem quotientMembership_mk (x y : V) :
    quotientMembership trans G refl (Quotient.mk _ x) (Quotient.mk _ y) ↔ GenericMember G x y := Iff.rfl

/-- Evaluation in the generic name quotient agrees with ground forcing
for every standard finite membership formula. -/
theorem name_quotient_truth {n : Nat} (φ : OpenTuring.FirstOrder.MembershipFragment.Formula n) (env : Fin n → V) :
    φ.eval (quotientMembership trans G refl) (Quotient.mk (nameSetoid trans G refl) ∘ env) ↔
      ∃ p, G.holds p ∧ nameLanguage.Forces Q order p φ env := by
  apply G.truth nameLanguage trans (name_language_monotone trans) refl
    (quotientMembership trans G refl) (Quotient.mk (nameSetoid trans G refl)) Quotient.mk_surjective
  · intro a b
    have eqn : Quotient.mk (nameSetoid trans G refl) a = Quotient.mk _ b ↔ GenericEqual G a b := Quotient.eq
    exact eqn.trans (exists_congr fun p => and_congr_right fun _ => (eqn_eval Q order p a b).symm)
  · intro a b
    change GenericMember G a b ↔ _
    exact exists_congr fun p => and_congr_right fun _ => (mem_eval Q order p a b).symm

end OpenTuring.SetTheory.Forcing
