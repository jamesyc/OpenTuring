module
public import OpenTuring.SetTheory.Forcing.Rank.Below
public import OpenTuring.SetTheory.Forcing.Rank.Factorization

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem condition_def (Q order A : V) : ℒₛₑₜ-relation[V] (fun p x =>
    ForcesBelow Q order p (.mem 0 1 : Formula 2) ![x,A]) := by
  exact definable_below_pair (.mem 0 1 : Formula 2) Q order _ _ _
    (DefinableFunction.projection 0) (DefinableFunction.projection 1) (DefinableFunction.const A)

/-- Entries appearing in a child of the iterand name, together with
every reweighting of their child names. The latter permits mixing by a
decision made in an initial segment of the iteration. -/
@[expose] noncomputable def nameEntries (Q A : V) : V :=
  let raw := ⋃ˢ domain A
  raw ∪ (domain raw ×ˢ Q)

theorem child_in_nameEntries {Q A x : V} (child : x ∈ domain A) : x ⊆ nameEntries Q A :=
  fun e he => mem_union_iff.mpr (.inl (mem_sUnion_iff.mpr ⟨x,child,he⟩))

/-- Successor of a forcing iteration whose next order extends partial
functions. The second coordinate is a bounded name for a condition,
and the first coordinate forces it to belong to the iterand.
The power-set bound contains every child of A and is closed under unions
of names, as required for lower bounds of descending chains. -/
noncomputable def successorPoset (Q order A : V) : V :=
  boundedRelationGraph Q (℘ (nameEntries Q A)) _ (condition_def Q order A)

theorem successorPoset_reads (Q order A p x : V) :
    (⟨p,x⟩ₖ : V) ∈ successorPoset Q order A ↔ p ∈ Q ∧ x ∈ ℘ (nameEntries Q A) ∧
      ForcesBelow Q order p (.mem 0 1 : Formula 2) ![x,A] := boundedRelationGraph_reads

theorem successorPoset_subset (Q order A : V) :
    successorPoset Q order A ⊆ Q ×ˢ (℘ (nameEntries Q A)) := fun _ h => (mem_boundedRelationGraph.mp h).1

private def extendsForm : SetTheorySemisentence 2 := “x y. ∀ z ∈ y, z ∈ x”
private def extendsExpr : Formula 2 := OpenTuring.FirstOrder.MembershipFragment.lower extendsForm id Empty.elim

private theorem extends_eval {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (x y : M) :
    extendsExpr.eval (· ∈ ·) ![x,y] ↔ y ⊆ x := by
  have law : extendsExpr.eval (· ∈ ·) ![x,y] ↔ extendsForm.Evalb ![x,y] := by
    simpa only [extendsExpr,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using
      OpenTuring.FirstOrder.MembershipFragment.lower_eval (V := M) extendsForm id Empty.elim ![x,y]
  exact law.trans (by simp [extendsForm,Subset])

private def Extends (Q order u v : V) : Prop :=
  Refines order (kpair.π₁ u) (kpair.π₁ v) ∧
    ForcesBelow Q order (kpair.π₁ u) extendsExpr ![kpair.π₂ u,kpair.π₂ v]

private theorem extends_def (Q order : V) : ℒₛₑₜ-relation[V] (Extends Q order) := by
  apply Definable.and (R := fun e : Fin 2 → V => Refines order (kpair.π₁ (e 0)) (kpair.π₁ (e 1)))
  · unfold Refines
    definability
  · exact definable_below_pair extendsExpr Q order _ _ _
      (DefinableFunction₁.comp (F := kpair.π₁) (DefinableFunction.projection 0))
      (DefinableFunction₁.comp (F := kpair.π₂) (DefinableFunction.projection 0))
      (DefinableFunction₁.comp (F := kpair.π₂) (DefinableFunction.projection 1))

noncomputable def successorOrder (Q order A : V) : V :=
  let P := successorPoset Q order A
  boundedRelationGraph P P (Extends Q order) (extends_def Q order)

theorem successorOrder_subset (Q order A : V) :
    successorOrder Q order A ⊆ successorPoset Q order A ×ˢ successorPoset Q order A := by
  intro z hz
  exact (mem_boundedRelationGraph (A := successorPoset Q order A)
    (B := successorPoset Q order A) (R := Extends Q order)
    (defined := extends_def Q order) |>.mp hz).1

theorem mem_bounded_graph_iff {X Y e : V} {S : V → V → Prop} {d : ℒₛₑₜ-relation[V] S} :
    e ∈ boundedRelationGraph X Y S d ↔ ∃ p ∈ X, ∃ q ∈ Y, e = (⟨p,q⟩ₖ : V) ∧ S p q := by
  rw [mem_boundedRelationGraph]
  constructor
  · rintro ⟨prod,p,q,rfl,h⟩
    obtain ⟨u,hu,v,hv,eq⟩ := mem_prod_iff.mp prod
    obtain ⟨rfl,rfl⟩ := kpair_inj eq
    exact ⟨p,hu,q,hv,rfl,h⟩
  · rintro ⟨p,hp,q,hq,rfl,h⟩
    exact ⟨mem_prod_iff.mpr ⟨p,hp,q,hq,rfl⟩,p,q,rfl,h⟩

def successorPosetDef : SetTheorySemisentence 4 :=
  let force := forcesBelowDef (.mem 0 1 : Formula 2)
  “out Q o A. ∃ D U I pairs entries B, !domain.dfn D A ∧ !sUnion.dfn U D ∧ !domain.dfn I U ∧
    !prod.dfn pairs I Q ∧ !union.dfn entries U pairs ∧ !power.dfn B entries ∧
    ∀ e, e ∈ out ↔ ∃ p ∈ Q, ∃ x ∈ B, !kpair.dfn e p x ∧ !force Q o p x A”

theorem successorPoset_defines : ℒₛₑₜ-function₃[V] successorPoset via successorPosetDef := by
  have force := forcesBelow_pair_defines (V := V) (.mem 0 1 : Formula 2)
  refine .mk fun v => ?_
  rw [mem_ext_iff]
  simp [successorPosetDef,nameEntries,domain.defined.iff,sUnion.defined.iff,prod.defined.iff,union.defined.iff,power.defined.iff,kpair.defined.iff,force.iff,
    successorPoset,mem_bounded_graph_iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

def successorOrderDef : SetTheorySemisentence 4 :=
  let force := forcesBelowDef extendsExpr
  “out Q o A. ∃ S, !successorPosetDef S Q o A ∧ ∀ e, e ∈ out ↔ ∃ u ∈ S, ∃ v ∈ S, !kpair.dfn e u v ∧
    ∃ p q x y, !kpair.π₁.dfn p u ∧ !kpair.π₁.dfn q v ∧ !kpair.π₂.dfn x u ∧ !kpair.π₂.dfn y v ∧
      (∃ pair ∈ o, !kpair.dfn pair p q) ∧ !force Q o p x y”

theorem successorOrder_defines : ℒₛₑₜ-function₃[V] successorOrder via successorOrderDef := by
  have force := forcesBelow_pair_defines (V := V) extendsExpr
  refine .mk fun v => ?_
  rw [mem_ext_iff]
  simp [successorOrderDef,successorPoset_defines.iff,kpair.defined.iff,kpair.π₁.defined.iff,kpair.π₂.defined.iff,
    force.iff,successorOrder,Extends,Refines,mem_bounded_graph_iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

variable {Q order A : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (refl : ∀ p ∈ Q, Refines order p p)
variable {one : V} (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

private theorem decompose {u : V} (hu : u ∈ successorPoset Q order A) :
    u = (⟨kpair.π₁ u,kpair.π₂ u⟩ₖ : V) ∧ kpair.π₁ u ∈ Q := by
  obtain ⟨inside,_⟩ := mem_boundedRelationGraph.mp hu
  obtain ⟨a,ha,b,_,rfl⟩ := mem_prod_iff.mp inside
  simp only [kpair.π₁_kpair,kpair.π₂_kpair,ha,and_true]

include topIn top in
/-- The successor order can be tested exactly in all initial generic
extensions containing its first coordinate. -/
theorem successorOrder_reads [Countable V] {u v : V}
    (hu : u ∈ successorPoset Q order A) (hv : v ∈ successorPoset Q order A) :
    Refines (successorOrder Q order A) u v ↔ Refines order (kpair.π₁ u) (kpair.π₁ v) ∧
      ∀ H : GroundGeneric Q (Refines order), H.holds (kpair.π₁ u) →
        letI := generic_extension_zf trans H refl topIn top
        (genericNameModel trans H refl).val (kpair.π₂ v) ⊆ (genericNameModel trans H refl).val (kpair.π₂ u) := by
  change (⟨u,v⟩ₖ : V) ∈ boundedRelationGraph
    (successorPoset Q order A) (successorPoset Q order A)
    (Extends Q order) (extends_def Q order) ↔ _
  rw [boundedRelationGraph_reads]
  simp only [hu,hv,true_and,Extends]
  apply and_congr_right
  intro _
  rw [below_iff_every_generic trans refl (decompose hu).2]
  apply forall_congr' fun H => forall_congr' fun _ => ?_
  letI := generic_extension_zf trans H refl topIn top
  let N := genericNameModel trans H refl
  have eq : N.val ∘ ![kpair.π₂ u,kpair.π₂ v] = ![N.val (kpair.π₂ u),N.val (kpair.π₂ v)] := by funext i; fin_cases i <;> rfl
  exact eq.symm ▸ extends_eval (N.val (kpair.π₂ u)) (N.val (kpair.π₂ v))

/-- The two-step order inherits reflexivity, transitivity, and a top
condition when the empty graph belongs to the iterand in every extension. -/
theorem successor_order_laws [Countable V]
    (emptyIn : ∀ H : GroundGeneric Q (Refines order), letI := generic_extension_zf trans H refl topIn top
      (∅ : GenericExtension trans H refl) ∈ (genericNameModel trans H refl).val A) :
    let P := successorPoset Q order A
    let R := successorOrder Q order A
    let last := (⟨one,∅⟩ₖ : V)
    (∀ p ∈ P, Refines R p p) ∧
      (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines R a b → Refines R b c → Refines R a c) ∧
      last ∈ P ∧ ∀ p ∈ P, Refines R p last := by
  let P := successorPoset Q order A
  let read := fun {u v : V} (hu : u ∈ P) (hv : v ∈ P) => successorOrder_reads trans refl topIn top hu hv
  have emptyValue (H : GroundGeneric Q (Refines order)) : letI := generic_extension_zf trans H refl topIn top
      (genericNameModel trans H refl).val ∅ = ∅ := by
    letI := generic_extension_zf trans H refl topIn top
    let N := genericNameModel trans H refl
    exact mem_ext_iff.mpr fun z => ⟨fun hz => by
      obtain ⟨_,_,entry,_,_⟩ := (N.members z ∅).mp hz
      exact (not_mem_empty entry).elim,fun hz => (not_mem_empty hz).elim⟩
  have last : (⟨one,∅⟩ₖ : V) ∈ P := by
    apply (successorPoset_reads Q order A one ∅).mpr
    refine ⟨topIn,mem_power_iff.mpr (empty_subset _),(below_iff_every_generic trans refl topIn _ _).mpr ?_⟩
    intro H _
    change (genericNameModel trans H refl).val ∅ ∈ (genericNameModel trans H refl).val A
    exact (emptyValue H).symm ▸ emptyIn H
  refine ⟨fun a ha => (read ha ha).mpr ⟨refl _ (decompose ha).2,fun _ _ => subset_refl _⟩,?_,last,?_⟩
  · intro a ha b hb c hc ab bc
    obtain ⟨ab₁,ab₂⟩ := (read ha hb).mp ab
    obtain ⟨bc₁,bc₂⟩ := (read hb hc).mp bc
    exact (read ha hc).mpr ⟨trans _ (decompose ha).2 _ (decompose hb).2 _ (decompose hc).2 ab₁ bc₁,
      fun H active => subset_trans (bc₂ H (H.weakens active (decompose hb).2 ab₁)) (ab₂ H active)⟩
  · intro a ha
    apply (read ha last).mpr
    simp only [kpair.π₁_kpair,kpair.π₂_kpair]
    refine ⟨top _ (decompose ha).2,fun H _ => ?_⟩
    letI := generic_extension_zf trans H refl topIn top
    rw [emptyValue H]
    exact empty_subset _

include trans refl topIn top in
/-- The first-coordinate projection has the lift required by the
factor theorem. Strengthening the initial condition keeps the same
name for the second coordinate. -/
theorem successor_projection [Countable V] :
    let P := successorPoset Q order A
    let R := successorOrder Q order A
    ∃ π ∈ Q ^ P, (∀ u ∈ P, value π u = kpair.π₁ u) ∧
      (∀ u ∈ P, ∀ v ∈ P, Refines R v u → Refines order (value π v) (value π u)) ∧
      ∀ u ∈ P, ∀ q ∈ Q, Refines order q (value π u) →
        ∃ v ∈ P, Refines R v u ∧ Refines order (value π v) q := by
  let P := successorPoset Q order A
  let π := functionGraphOver P kpair.π₁ (by definability)
  have fn : π ∈ Q ^ P := functionGraphOver_function _ _ _ _ fun x hx => (decompose hx).2
  letI := IsFunction.of_mem fn
  have first (u : V) (hu : u ∈ P) : value π u = kpair.π₁ u :=
    value_of_entry ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hu,rfl⟩)
  have read := fun {u v : V} (hu : u ∈ P) (hv : v ∈ P) => successorOrder_reads trans refl topIn top hu hv
  refine ⟨π,fn,first,fun u hu v hv h => ?_,fun u hu q hq below => ?_⟩
  · rw [first v hv,first u hu]
    exact ((read hv hu).mp h).1
  · let x := kpair.π₂ u
    have h := (successorPoset_reads Q order A (kpair.π₁ u) x).mp ((decompose hu).1 ▸ hu)
    have stronger : Refines order q (kpair.π₁ u) := first u hu ▸ below
    let v := (⟨q,x⟩ₖ : V)
    have hv : v ∈ P := (successorPoset_reads Q order A q x).mpr ⟨hq,h.2.1,fun t ht tq =>
      h.2.2 t ht (trans t ht q hq _ h.1 tq stronger)⟩
    refine ⟨v,hv,(read hv hu).mpr ?_,?_⟩
    · simp only [v,kpair.π₁_kpair,kpair.π₂_kpair]
      exact ⟨stronger,fun _ _ => subset_refl _⟩
    · simpa only [first v hv,v,kpair.π₁_kpair] using refl q hq

theorem successor_value_mem [Countable V] (H : GroundGeneric Q (Refines order)) {u : V}
    (hu : u ∈ successorPoset Q order A) (active : H.holds (kpair.π₁ u)) :
    (genericNameModel trans H refl).val (kpair.π₂ u) ∈ (genericNameModel trans H refl).val A := by
  have h := (successorPoset_reads Q order A (kpair.π₁ u) (kpair.π₂ u)).mp ((decompose hu).1 ▸ hu)
  exact (below_iff_every_generic trans refl h.1 _ _).mp h.2.2 H active

include topIn top in
/-- A subset comparison true in one generic is already decided by an
initial condition for all generics through it. -/
theorem subset_decider [Countable V] (H : GroundGeneric Q (Refines order)) (x y : V)
    (sub : (genericNameModel trans H refl).val x ⊆ (genericNameModel trans H refl).val y) :
    ∃ q, H.holds q ∧ ∀ K : GroundGeneric Q (Refines order), K.holds q →
      (genericNameModel trans K refl).val x ⊆ (genericNameModel trans K refl).val y := by
  have reads (K : GroundGeneric Q (Refines order)) :
      extendsExpr.eval (quotientMembership trans K refl) (Quotient.mk (nameSetoid trans K refl) ∘ ![y,x]) ↔
      (genericNameModel trans K refl).val x ⊆ (genericNameModel trans K refl).val y := by
    letI := generic_extension_zf trans K refl topIn top
    let N := genericNameModel trans K refl
    have array : N.val ∘ ![y,x] = ![N.val y,N.val x] := by funext i; fin_cases i <;> rfl
    exact array.symm ▸ extends_eval (N.val y) (N.val x)
  obtain ⟨q,hq,force⟩ := (generic_below_truth trans refl H _ _).mp ((reads H).mpr sub)
  exact ⟨q,hq,fun K hk => (reads K).mp ((below_iff_every_generic trans refl (H.condition _ hq) _ _).mp force K hk)⟩

include topIn top in
/-- In an initial generic extension, each stronger iterand condition has
a representative extending the original pair. Its first coordinate is
still in the initial generic filter. -/
theorem successor_lift_value [Countable V] (H : GroundGeneric Q (Refines order)) {u : V}
    (hu : u ∈ successorPoset Q order A) (active : H.holds (kpair.π₁ u)) (z : GenericExtension trans H refl)
    (inside : z ∈ (genericNameModel trans H refl).val A)
    (strong : (genericNameModel trans H refl).val (kpair.π₂ u) ⊆ z) :
    ∃ v ∈ successorPoset Q order A, H.holds (kpair.π₁ v) ∧ Refines (successorOrder Q order A) v u ∧
      (genericNameModel trans H refl).val (kpair.π₂ v) = z := by
  letI := generic_extension_zf trans H refl topIn top
  let N := genericNameModel trans H refl
  obtain ⟨b,p,entry,gp,rfl⟩ := (N.members z A).mp inside
  have here : (.mem 0 1 : Formula 2).eval (· ∈ ·) (N.val ∘ ![b,A]) := inside
  obtain ⟨t,ht,mem⟩ := (generic_below_truth trans refl H _ _).mp here
  obtain ⟨q,hq,decided⟩ := subset_decider trans refl topIn top H (kpair.π₂ u) b strong
  obtain ⟨s,hs,st,sq⟩ := H.directed ht hq
  obtain ⟨r,hr,rs,ru⟩ := H.directed hs active
  have rt := trans _ (H.condition _ hr) _ (H.condition _ hs) _ (H.condition _ ht) rs st
  have rq := trans _ (H.condition _ hr) _ (H.condition _ hs) _ (H.condition _ hq) rs sq
  let v := (⟨r,b⟩ₖ : V)
  have hv : v ∈ successorPoset Q order A := (successorPoset_reads _ _ _ _ _).mpr
    ⟨H.condition _ hr,mem_power_iff.mpr (child_in_nameEntries (mem_domain_of_kpair_mem entry)),fun a ha ar =>
      mem a ha (trans a ha r (H.condition _ hr) t (H.condition _ ht) ar rt)⟩
  refine ⟨v,hv,by simpa only [v,kpair.π₁_kpair] using hr, (successorOrder_reads trans refl topIn top hv hu).mpr ?_,by simp only [v,kpair.π₂_kpair]; rfl⟩
  simp only [v,kpair.π₁_kpair,kpair.π₂_kpair]
  refine ⟨ru,fun K hk => ?_⟩
  exact decided K (K.weakens hk (H.condition _ hq) rq)

end OpenTuring.SetTheory.Forcing
