module
public import OpenTuring.Theory.I0.Iteration.Limit.FirstLimitIdentification

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.FirstOrder.MembershipFragment


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto each

/-- A definable sequence whose next value is obtained by the current map
has a single limit image from the specified time onward. -/
theorem Witness.limit_value_along {n v : V} (time : n ∈ (ω : V)) (f : V → V) (defined : ℒₛₑₜ-function₁[V] f)
    (known : ∀ i ∈ (ω : V), n ⊆ i → RelativeConstructible X (f i))
    (steps : ∀ i ∈ (ω : V), n ⊆ i → MapAt X (kpair.π₁ (znth history i)) (f i) (f (SetTheory.succ i)))
    (first : LimitValueAt X history n (f n) v) : ∀ i ∈ (ω : V), n ⊆ i → LimitValueAt X history i (f i) v := by
  let P (i : V) := n ⊆ i → LimitValueAt X history i (f i) v
  have defP : ℒₛₑₜ-predicate[V] P := by
    let args : Fin 5 → (Fin 1 → V) → V := ![fun _ => X,fun _ => history,fun e => e 0,fun e => f (e 0),fun _ => v]
    have fields (i : Fin 5) : (ℒₛₑₜ).DefinableFunction (args i) := by
      fin_cases i
      · exact DefinableFunction.const X
      · exact DefinableFunction.const history
      · exact DefinableFunction.projection 0
      · exact defined
      · exact DefinableFunction.const v
    have loc := Definable.substitution (f := args) (limitValueAt_defines (V := V)).to_definable fields
    have bound : ℒₛₑₜ-predicate[V] (fun i => n ⊆ i) :=
      letI := (Subset.defined_isSubsetOf (V := V)).to_definable
      DefinableRel.comp (P := Subset) (DefinableFunction.const n) (DefinableFunction.projection 0)
    exact bound.imp loc
  apply naturalNumber_induction P defP
  · intro before
    have same : n = (0 : V) := subset_antisymm before (by simpa only [zero_def] using empty_subset n)
    exact same ▸ first
  · intro i hi previous after
    rcases natural_below_successor time hi after with same | before
    · exact same ▸ first
    obtain ⟨p,atP,collapse⟩ := previous before
    exact ⟨p,w.ambient_limit_map_coherent closed clock pairs onto (fun j hj => (each j hj).1) hi
      (known i hi before) (steps i hi before) atP,collapse⟩

theorem Witness.limit_value_membership {n a b x y : V} (hn : n ∈ (ω : V))
    (ha : RelativeConstructible X a) (hb : RelativeConstructible X b)
    (first : LimitValueAt X history n a x) (second : LimitValueAt X history n b y) : x ∈ y ↔ a ∈ b := by
  obtain ⟨j,reads,elementary⟩ := w.first_limit_elementary closed clock pairs onto each hn
  let u : ConstructiblePoint X := ⟨a,ha⟩
  let v : ConstructiblePoint X := ⟨b,hb⟩
  rw [(reads u x).mp first,(reads v y).mp second]
  exact (elementary (.mem 0 1) ![u,v]).symm

/-- Membership in the image carrier can be tested on the component images
at arbitrarily late times. -/
theorem Witness.image_carrier_covered {n Y y : V} (hn : n ∈ (ω : V))
    (carrier : LimitValueAt X history n X Y) (inside : y ∈ Y) :
    ∃ m ∈ (ω : V), n ⊆ m ∧ ∃ x ∈ X, LimitValueAt X history m x y := by
  let states := fun k hk => (each k hk).1
  have fixed (i : V) (hi : i ∈ (ω : V)) (_ : n ⊆ i) : MapAt X (kpair.π₁ (znth history i)) X X :=
    ((states i hi).2.choose_spec).fixesCarrier
  have later := w.limit_value_along closed clock pairs onto each hn (fun _ => X) (DefinableFunction.const X)
    (fun _ _ _ => base_in_class X) fixed carrier
  obtain ⟨p,_,atY⟩ := carrier
  have yIn := TransitiveClass.mem (P := AmbientCollapsed X history) (show AmbientCollapsed X history Y from ⟨p,atY⟩) inside
  obtain ⟨q,atQ⟩ := yIn
  obtain ⟨m,hm,nm,qm⟩ := common_time hn atQ.node.1.2.1
  obtain ⟨x,hx,rep⟩ := w.ambient_limit_at_later_time closed clock pairs onto states
    (w.ambient_limit_reads_self closed clock pairs onto states atQ.node) hm qm
  have hit : LimitValueAt X history m x y := ⟨q,rep,atQ⟩
  exact ⟨m,hm,nm,x,(w.limit_value_membership closed clock pairs onto each hm hx (base_in_class X) hit (later m hm nm)).mp inside,hit⟩

/-- A subset descends to the limit if its pullbacks are constructible and
the finite maps carry each pullback to the next. -/
theorem Witness.subset_from_coherent_pullbacks {n Y S : V} (hn : n ∈ (ω : V))
    (carrier : LimitValueAt X history n X Y) (sub : S ⊆ Y) (F : V → V) (defined : ℒₛₑₜ-function₁[V] F)
    (known : ∀ i ∈ (ω : V), n ⊆ i → RelativeConstructible X (F i))
    (subset : F n ⊆ X)
    (steps : ∀ i ∈ (ω : V), n ⊆ i → MapAt X (kpair.π₁ (znth history i)) (F i) (F (SetTheory.succ i)))
    (reads : ∀ i ∈ (ω : V), n ⊆ i → ∀ a ∈ X, ∀ y, LimitValueAt X history i a y → (a ∈ F i ↔ y ∈ S)) :
    AmbientCollapsed X history S := by
  let Point := ConstructiblePoint X
  let Model := Subtype (AmbientCollapsed X history)
  letI := class_zf X
  letI := w.ambient_collapsed_nonempty closed clock pairs onto (fun i hi => (each i hi).1)
    (w.ambient_limit_wellFounded closed clock pairs onto each)
  letI := w.ambient_collapsed_zf closed clock pairs onto (fun i hi => (each i hi).1)
    (w.ambient_limit_wellFounded closed clock pairs onto each)
  obtain ⟨j,graph,elementary⟩ := w.first_limit_elementary closed clock pairs onto each hn
  let a : Point := ⟨F n,known n hn (subset_refl n)⟩
  let C := basePoint X
  have hit : LimitValueAt X history n (F n) (j a).val := (graph a _).mpr rfl
  have along := w.limit_value_along closed clock pairs onto each hn F defined known steps hit
  let subsetTest : OpenTuring.FirstOrder.MembershipFragment.Formula 2 := (.imp (.mem 0 1) (.mem 0 2) : OpenTuring.FirstOrder.MembershipFragment.Formula 3).universal
  have source : subsetTest.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) ![a,C] := by
    simp only [subsetTest,OpenTuring.FirstOrder.MembershipFragment.Formula.eval_universal,OpenTuring.FirstOrder.MembershipFragment.Formula.eval]
    exact fun z hz => subset z.val hz
  have mapSub := (elementary subsetTest ![a,C]).mp source
  simp only [subsetTest,OpenTuring.FirstOrder.MembershipFragment.Formula.eval_universal,OpenTuring.FirstOrder.MembershipFragment.Formula.eval] at mapSub
  have inside : (j a).val ⊆ Y := by
    rw [(graph C _).mp carrier]
    exact (TransitiveClass.subset_iff (j a) (j C)).mp mapSub
  suffices (j a).val = S from this ▸ (j a).property
  apply mem_ext_iff.mpr
  intro y
  by_cases hy : y ∈ Y
  · obtain ⟨m,hm,nm,t,ht,atT⟩ := w.image_carrier_covered closed clock pairs onto each hn carrier hy
    exact (w.limit_value_membership closed clock pairs onto each hm (class_mem (base_in_class X) ht)
      (known m hm nm) atT (along m hm nm)).trans (reads m hm nm t ht y atT)
  · exact ⟨fun h => (hy (inside y h)).elim,fun h => (hy (sub y h)).elim⟩

end OpenTuring.Theory.I0.Iteration
