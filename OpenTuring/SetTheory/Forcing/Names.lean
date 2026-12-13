module
public import OpenTuring.SetTheory.Graphs.BoundedRelation

public section
namespace OpenTuring.SetTheory.Forcing

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Ground-model greatest fixed point of a monotone operation on subsets
of a set. Its construction takes place in the model's own powerset. -/
theorem greatest_fixed_point (D : V) (F : V → V) (defined : ℒₛₑₜ-function₁[V] F)
    (bounded : ∀ A ⊆ D, F A ⊆ D) (monotone : ∀ A B : V, A ⊆ B → F A ⊆ F B) :
    ∃ G ⊆ D, F G = G ∧ ∀ A ⊆ D, A ⊆ F A → A ⊆ G := by
  let family := sep (℘ D) (fun A => A ⊆ F A) (by definability)
  let G := ⋃ˢ family
  have good {A : V} : A ∈ family ↔ A ⊆ D ∧ A ⊆ F A := by simp only [family,mem_sep_iff,mem_power_iff]
  have largest (A : V) (sub : A ⊆ D) (post : A ⊆ F A) : A ⊆ G :=
    fun x hx => mem_sUnion_iff.mpr ⟨A,good.mpr ⟨sub,post⟩,hx⟩
  have sub : G ⊆ D := by
    intro x hx
    obtain ⟨A,ha,ax⟩ := mem_sUnion_iff.mp hx
    exact (good.mp ha).1 x ax
  have post : G ⊆ F G := by
    intro x hx
    obtain ⟨A,ha,ax⟩ := mem_sUnion_iff.mp hx
    obtain ⟨ad,ap⟩ := good.mp ha
    exact monotone A G (largest A ad ap) x (ap x ax)
  exact ⟨G,sub,subset_antisymm (largest (F G) (bounded G sub) (monotone G (F G) post)) post,largest⟩

/-- Names are ground sets of (child,condition) entries. The order graph
uses the stronger condition in the first coordinate. -/
@[expose] def Refines (order p q : V) : Prop := (⟨p,q⟩ₖ : V) ∈ order

@[expose] def NameEntry (Q x a u : V) : Prop := u ∈ Q ∧ (⟨a,u⟩ₖ : V) ∈ x

@[expose] def PairEntry (R x y p : V) : Prop := (⟨(⟨x,y⟩ₖ : V),p⟩ₖ : V) ∈ R

/-- Each active child of the left name can, densely, be matched by an
active child of the right name. Equality of those children is supplied
by the relation in the last argument. -/
@[expose] def MatchChildren (Q order : V) (R : V → V → V → Prop) (x y p : V) : Prop :=
  ∀ a u, NameEntry Q x a u → ∀ q ∈ Q, Refines order q p → Refines order q u →
    ∃ t ∈ Q, Refines order t q ∧ ∃ b v, NameEntry Q y b v ∧ Refines order t v ∧ R a b t

@[expose] def EqualityStep (Q order : V) (R : V → V → V → Prop) (x y p : V) : Prop :=
  MatchChildren Q order R x y p ∧ MatchChildren Q order (fun b a t => R a b t) y x p

private theorem match_mono {Q order x y p : V} {R T : V → V → V → Prop}
    (imp : ∀ a b t, R a b t → T a b t) (h : MatchChildren Q order R x y p) : MatchChildren Q order T x y p := by
  intro a u entry q hq below active
  obtain ⟨t,ht,strong,b,v,child,live,matched⟩ := h a u entry q hq below active
  exact ⟨t,ht,strong,b,v,child,live,imp a b t matched⟩

theorem EqualityStep.mono {Q order x y p : V} {R T : V → V → V → Prop}
    (imp : ∀ a b t, R a b t → T a b t) (h : EqualityStep Q order R x y p) : EqualityStep Q order T x y p :=
  ⟨match_mono imp h.1,match_mono (fun b a t => imp a b t) h.2⟩

private def matchDef : SetTheorySemisentence 7 :=
  “Q ord R x y p reversed. ∀ a u, u ∈ Q → (∃ e ∈ x, !kpair.dfn e a u) →
    ∀ q ∈ Q, (∃ e ∈ ord, !kpair.dfn e q p) → (∃ e ∈ ord, !kpair.dfn e q u) →
    ∃ t ∈ Q, (∃ e ∈ ord, !kpair.dfn e t q) ∧ ∃ b v, v ∈ Q ∧ (∃ e ∈ y, !kpair.dfn e b v) ∧
      (∃ e ∈ ord, !kpair.dfn e t v) ∧ ∃ pair, ((!isEmpty reversed ∧ !kpair.dfn pair a b) ∨
        (¬!isEmpty reversed ∧ !kpair.dfn pair b a)) ∧ ∃ e ∈ R, !kpair.dfn e pair t”

private theorem match_defines : Defined (fun v : Fin 7 → V =>
    MatchChildren (v 0) (v 1) (fun a b t => (v 6 = ∅ ∧ PairEntry (v 2) a b t) ∨ (v 6 ≠ ∅ ∧ PairEntry (v 2) b a t))
      (v 3) (v 4) (v 5)) matchDef := by
  classical
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  refine .mk fun v => ?_
  by_cases h : v 6 = ∅ <;> simp [matchDef,MatchChildren,Refines,NameEntry,PairEntry,empty.iff,kpair.defined.iff,
    Matrix.comp_vecCons',Matrix.vec_single_eq_const,Function.comp_def,h,and_assoc]

private def stepDef : SetTheorySemisentence 6 :=
  “Q ord R x y p. ∃ z o, !isEmpty z ∧ !succ.dfn o z ∧ !matchDef Q ord R x y p z ∧ !matchDef Q ord R y x p o”

private theorem step_defines : Defined (fun v : Fin 6 → V =>
    EqualityStep (v 0) (v 1) (PairEntry (v 2)) (v 3) (v 4) (v 5)) stepDef := by
  classical
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  have zero : ¬IsNonempty (∅ : V) := by rintro ⟨z,hz⟩; exact not_mem_empty hz
  have nonempty : IsNonempty (SetTheory.succ (∅ : V)) := ⟨∅,mem_succ_self _⟩
  have different : SetTheory.succ (∅ : V) ≠ ∅ := ne_empty_iff_isNonempty.mpr nonempty
  exact .mk fun v => by simp [stepDef,match_defines.iff,EqualityStep,empty.iff,succ.defined.iff,
    Matrix.comp_vecCons',Matrix.vec_single_eq_const,Function.comp_def,zero,nonempty,different]

private theorem separation_family (D : V) (R : V → V → Prop) (encoded : ℒₛₑₜ-relation[V] R) :
    ∃ F : V → V, (ℒₛₑₜ-function₁[V] F) ∧ ∀ a z, z ∈ F a ↔ z ∈ D ∧ R a z := by
  let F (a : V) := sep D (R a) (by definability)
  have law (a z : V) : z ∈ F a ↔ z ∈ D ∧ R a z := mem_sep_iff
  let spec (A a : V) := ∀ z, z ∈ A ↔ z ∈ D ∧ R a z
  have d : ℒₛₑₜ-relation[V] spec := by unfold spec; definability
  refine ⟨F,d.of_iff (fun v => ?_),law⟩
  change v 0 = F (v 1) ↔ ∀ z, z ∈ v 0 ↔ z ∈ D ∧ R (v 1) z
  rw [mem_ext_iff]
  simp only [law]

/-- The standard Boolean-valued equality equation compares a child of
each name in both directions. Its positive dependence on child equality
allows a fixed-point construction inside a ground model of Z.
See S. Sabean, BooleanValuedAnalysis/Semantics.lean, commit b3a635d3. -/
theorem equality_table (Q order S : V) :
    ∃ G ⊆ (S ×ˢ S) ×ˢ Q,
      (∀ x y p, PairEntry G x y p ↔ x ∈ S ∧ y ∈ S ∧ p ∈ Q ∧ EqualityStep Q order (PairEntry G) x y p) ∧
      ∀ R ⊆ (S ×ˢ S) ×ˢ Q, (∀ x y p, PairEntry R x y p → EqualityStep Q order (PairEntry R) x y p) → R ⊆ G := by
  let D := (S ×ˢ S) ×ˢ Q
  let accept (R z : V) := EqualityStep Q order (PairEntry R) (kpair.π₁ (kpair.π₁ z)) (kpair.π₂ (kpair.π₁ z)) (kpair.π₂ z)
  have encoded : ℒₛₑₜ-relation[V] accept := by
    have h := (step_defines (V := V)).to_definable
    exact FFL.FirstOrder.Language.Definable.substitution h (f := ![fun _ => Q,fun _ => order,fun e : Fin 2 → V => e 0,
      fun e => kpair.π₁ (kpair.π₁ (e 1)),fun e => kpair.π₂ (kpair.π₁ (e 1)),fun e => kpair.π₂ (e 1)]) (by
        intro i
        have cases : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
        rcases cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> definability)
  obtain ⟨F,defined,law⟩ := separation_family D accept encoded
  have mono (R T : V) (sub : R ⊆ T) : F R ⊆ F T := by
    intro z hz
    obtain ⟨bounds,ok⟩ := (law R z).mp hz
    exact (law T z).mpr ⟨bounds,EqualityStep.mono (fun _ _ _ hit => sub _ hit) ok⟩
  obtain ⟨G,within,eq,largest⟩ := greatest_fixed_point D F defined (fun R _ z hz => ((law R z).mp hz).1) mono
  refine ⟨G,within,fun x y p => ?_,fun R bounds post => largest R bounds ?_⟩
  · change (⟨(⟨x,y⟩ₖ : V),p⟩ₖ : V) ∈ G ↔ _
    conv_lhs => rw [← eq]
    simp only [law,D,accept,kpair_mem_iff,kpair.π₁_kpair,kpair.π₂_kpair,and_assoc]
  · intro z hz
    have inD := bounds z hz
    obtain ⟨xy,inside,p,hp,rfl⟩ := mem_prod_iff.mp inD
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp inside
    exact (law R _).mpr ⟨inD,by simpa only [accept,kpair.π₁_kpair,kpair.π₂_kpair] using post x y p hz⟩

/-- A certificate is a set of comparisons closed under both dense
child-matching clauses. It is checked by one ground formula. -/
@[expose] def ComparisonCertificate (Q order R : V) : Prop :=
  ∀ x y p, PairEntry R x y p → p ∈ Q ∧ EqualityStep Q order (PairEntry R) x y p

@[expose] def ForcesEqual (Q order p x y : V) : Prop :=
  ∃ R : V, PairEntry R x y p ∧ ComparisonCertificate Q order R

@[expose] def ForcesMember (Q order p x y : V) : Prop :=
  p ∈ Q ∧ ∀ q ∈ Q, Refines order q p → ∃ t ∈ Q, Refines order t q ∧
    ∃ b v, NameEntry Q y b v ∧ Refines order t v ∧ ForcesEqual Q order t x b

private def pairEntryDef : SetTheorySemisentence 4 :=
  “R x y p. ∃ xy, !kpair.dfn xy x y ∧ ∃ e ∈ R, !kpair.dfn e xy p”

private theorem pairEntry_defines : ℒₛₑₜ-relation₄[V] PairEntry via pairEntryDef :=
  .mk fun v => by simp [pairEntryDef,PairEntry,kpair.defined.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private def certificateDef : SetTheorySemisentence 3 :=
  “Q order R. ∀ x y p, !pairEntryDef R x y p → p ∈ Q ∧ !stepDef Q order R x y p”

private theorem certificate_defines : ℒₛₑₜ-relation₃[V] ComparisonCertificate via certificateDef :=
  .mk fun v => by simp [certificateDef,ComparisonCertificate,pairEntry_defines.iff,step_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

def forcesEqualDef : SetTheorySemisentence 5 :=
  “Q order p x y. ∃ R, !pairEntryDef R x y p ∧ !certificateDef Q order R”

theorem forcesEqual_defines : Defined (fun v : Fin 5 → V => ForcesEqual (v 0) (v 1) (v 2) (v 3) (v 4)) forcesEqualDef :=
  .mk fun v => by simp [forcesEqualDef,ForcesEqual,pairEntry_defines.iff,certificate_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

def forcesMemberDef : SetTheorySemisentence 5 :=
  “Q order p x y. p ∈ Q ∧ ∀ q ∈ Q, (∃ e ∈ order, !kpair.dfn e q p) →
    ∃ t ∈ Q, (∃ e ∈ order, !kpair.dfn e t q) ∧ ∃ b v,
      (v ∈ Q ∧ ∃ e ∈ y, !kpair.dfn e b v) ∧ (∃ e ∈ order, !kpair.dfn e t v) ∧ !forcesEqualDef Q order t x b”

theorem forcesMember_defines : Defined (fun v : Fin 5 → V => ForcesMember (v 0) (v 1) (v 2) (v 3) (v 4)) forcesMemberDef :=
  .mk fun v => by simp [forcesMemberDef,ForcesMember,NameEntry,Refines,kpair.defined.iff,forcesEqual_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,and_assoc]


end OpenTuring.SetTheory.Forcing
