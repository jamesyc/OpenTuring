module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.FirstLimitModel

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (add add_succ succ_add zero_add add_mem_omega)
open OpenTuring.SetTheory.RelativeHierarchy


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem value_defined (X h : V) : ℒₛₑₜ-relation₃[V] (LimitValueAt X h) := by
  let := (ambientLimitAt_defines (V := V)).to_definable
  let := (ambientCollapseAt_defines (V := V)).to_definable
  unfold LimitValueAt
  definability

private theorem value_inside {X h i a x : V} (hit : LimitValueAt X h i a x) : RelativeConstructible X a := by
  obtain ⟨_,atP,_⟩ := hit
  simpa only [kpair.π₂_kpair] using atP.2.nodes.1.2.2

theorem time_le_add (i n : V) (hi : i ∈ (ω : V)) (hn : n ∈ (ω : V)) : i ⊆ add n i := by
  apply naturalNumber_induction (fun n => i ⊆ add n i) (by definability) _ _ n hn
  · rw [zero_add i hi]
  · intro k _ ih z hz
    rw [succ_add k i hi]
    exact mem_succ_iff.mpr (.inr (ih z hz))

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto each

private theorem value_exists {i a : V} (hi : i ∈ (ω : V)) (ha : RelativeConstructible X a) :
    ∃ x, LimitValueAt X history i a x := by
  obtain ⟨j,hit,_⟩ := w.first_limit_elementary closed clock pairs onto each hi
  exact ⟨_,(hit ⟨a,ha⟩ _).mpr rfl⟩

private theorem value_mem {i a b x y : V} (hi : i ∈ (ω : V))
    (l : LimitValueAt X history i a x) (r : LimitValueAt X history i b y) : x ∈ y ↔ a ∈ b := by
  have ha := value_inside l
  have hb := value_inside r
  obtain ⟨p,hp,px⟩ := l
  obtain ⟨q,hq,qy⟩ := r
  let states := fun j hj => (each j hj).1
  exact (w.ambient_collapseAt_reflects closed clock pairs onto states
    (w.ambient_limit_wellFounded closed clock pairs onto each) px qy).2.symm.trans
    (w.ambient_limit_map_mem_iff closed clock pairs onto states hi ha hb hp hq)

private theorem value_step {i a b x : V} (hi : i ∈ (ω : V))
    (l : LimitValueAt X history i a x) (edge : MapAt X (kpair.π₁ (znth history i)) a b) :
    LimitValueAt X history (SetTheory.succ i) b x := by
  have ha := value_inside l
  obtain ⟨p,hp,px⟩ := l
  exact ⟨p,w.ambient_limit_map_coherent closed clock pairs onto (fun j hj => (each j hj).1) hi ha edge hp,px⟩

private theorem value_later {m p x : V} (hm : m ∈ (ω : V)) (px : AmbientCollapseAt X history p x)
    (late : kpair.π₁ p ⊆ m) :
    ∃ a, LimitValueAt X history m a x := by
  let states := fun j hj => (each j hj).1
  obtain ⟨a,_,rep⟩ := w.ambient_limit_at_later_time closed clock pairs onto states
    (w.ambient_limit_reads_self closed clock pairs onto states px.node) hm late
  exact ⟨a,p,rep,px⟩

/-- Two collapsed values represented by the same element at corresponding times. -/
private def Matched (X h n x y : V) : Prop :=
  ∃ i ∈ (ω : V), ∃ a, LimitValueAt X (finiteTail h n) i a x ∧ LimitValueAt X h (add n i) a y

omit w closed clock pairs onto each in
private theorem matched_defined (X h n : V) : ℒₛₑₜ-relation[V] (Matched X h n) := by
  let := value_defined X (finiteTail h n)
  let := value_defined X h
  unfold Matched
  definability

variable {n : V} (hn : n ∈ (ω : V))
include hn

private theorem matched_later {i a x y : V} (hi : i ∈ (ω : V))
    (l : LimitValueAt X (finiteTail history n) i a x) (r : LimitValueAt X history (add n i) a y) :
    ∀ m ∈ (ω : V), i ⊆ m → ∃ b, LimitValueAt X (finiteTail history n) m b x ∧
      LimitValueAt X history (add n m) b y := by
  let P (m : V) := i ⊆ m → ∃ b, LimitValueAt X (finiteTail history n) m b x ∧ LimitValueAt X history (add n m) b y
  have defined : ℒₛₑₜ-predicate[V] P := by
    let := value_defined X (finiteTail history n)
    let := value_defined X history
    unfold P
    definability
  apply naturalNumber_induction P defined
  · intro le
    have eq := subset_antisymm le (by simpa only [zero_def] using empty_subset i)
    exact eq ▸ ⟨a,l,r⟩
  · intro m hm ih le
    rcases eq_or_lt_of_le (show (IsOrdinal.nat hi).toOrdinal ≤ (IsOrdinal.nat (ω_succ_closed hm)).toOrdinal from le) with eq | lt
    · have same : i = SetTheory.succ m := congrArg Ordinal.val eq
      exact same ▸ ⟨a,l,r⟩
    have before : i ⊆ m := by
      rcases mem_succ_iff.mp (show i ∈ SetTheory.succ m from lt) with eq | mem
      · rw [eq]
      · exact (IsOrdinal.nat hm).toIsTransitive.transitive i mem
    obtain ⟨b,bl,br⟩ := ih before
    have nat := add_mem_omega n m hn hm
    obtain ⟨_,state⟩ := (each _ nat).1.2
    have edge := state.classMap_at (⟨b,value_inside br⟩ : ConstructiblePoint X)
    refine ⟨_,value_step w closed clock pairs onto (finiteTail_steps hn each) hm bl (by
      simpa only [finiteTail_at _ _ hm] using edge),?_⟩
    rw [add_succ n m hm]
    exact value_step w closed clock pairs onto each nat br edge

private theorem matched_mem {x y u v : V} (a : Matched X history n x y) (b : Matched X history n u v) :
    x ∈ u ↔ y ∈ v := by
  obtain ⟨i,hi,_,l,r⟩ := a
  obtain ⟨j,hj,_,ll,rr⟩ := b
  obtain ⟨m,hm,im,jm⟩ := common_time hi hj
  obtain ⟨_,al,ar⟩ := matched_later w closed clock pairs onto each hn hi l r m hm im
  obtain ⟨_,bl,br⟩ := matched_later w closed clock pairs onto each hn hj ll rr m hm jm
  exact (value_mem w closed clock pairs onto (finiteTail_steps hn each) hm al bl).trans
    (value_mem w closed clock pairs onto each (add_mem_omega n m hn hm) ar br).symm

private theorem matched_total :
    (∀ x, AmbientCollapsed X (finiteTail history n) x → ∃ y, Matched X history n x y) ∧
    (∀ y, AmbientCollapsed X history y → ∃ x, Matched X history n x y) := by
  let tail := finiteTail_steps hn each
  constructor
  · rintro x ⟨p,px⟩
    have hi := px.node.1.2.1
    obtain ⟨a,l⟩ := value_later w closed clock pairs onto tail hi px (subset_refl _)
    obtain ⟨y,r⟩ := value_exists w closed clock pairs onto each (add_mem_omega n _ hn hi) (value_inside l)
    exact ⟨y,_,hi,a,l,r⟩
  · rintro y ⟨p,py⟩
    have hi := py.node.1.2.1
    obtain ⟨a,r⟩ := value_later w closed clock pairs onto each (add_mem_omega n _ hn hi) py (time_le_add _ n hi hn)
    obtain ⟨x,l⟩ := value_exists w closed clock pairs onto tail hi (value_inside r)
    exact ⟨x,_,hi,a,l,r⟩

/-- Internal Foundation identifies corresponding elements of the two transitive classes. -/
private theorem matched_eq {x y : V} (hit : Matched X history n x y) : x = y := by
  have copy := hit
  obtain ⟨_,_,_,⟨p,_,px⟩,_⟩ := copy
  obtain ⟨A,T,g,_,_,collapse,entry⟩ := px
  let bad := fun z : V => ∃ v, Matched X history n z v ∧ z ≠ v
  have defined : ℒₛₑₜ-predicate[V] bad := by
    let := matched_defined X history n
    unfold bad
    definability
  let B := sep T bad defined
  have member {z : V} : z ∈ B ↔ z ∈ T ∧ bad z := mem_sep_iff
  by_contra ne
  let : IsNonempty B := ⟨x,member.mpr ⟨(mem_of_mem_functions collapse.function entry).2,y,hit,ne⟩⟩
  obtain ⟨z,hz,minimal⟩ := SetTheory.foundation B
  obtain ⟨zt,v,zv,diff⟩ := member.mp hz
  have earlier {a b : V} (az : a ∈ z) (ab : Matched X history n a b) : a = b := by
    by_contra neq
    exact minimal a (member.mpr ⟨collapse.transitive.transitive z zt a az,b,ab,neq⟩) az
  obtain ⟨total,onto'⟩ := matched_total w closed clock pairs onto each hn
  have copy := zv
  obtain ⟨_,_,_,⟨pl,_,cl⟩,⟨pr,_,cr⟩⟩ := copy
  apply diff
  apply mem_ext_iff.mpr
  intro a
  constructor
  · intro az
    obtain ⟨b,ab⟩ := total a (TransitiveClass.mem (P := AmbientCollapsed X (finiteTail history n)) ⟨pl,cl⟩ az)
    exact (earlier az ab).symm ▸ (matched_mem w closed clock pairs onto each hn ab zv).mp az
  · intro av
    obtain ⟨b,ba⟩ := onto' a (TransitiveClass.mem (P := AmbientCollapsed X history) ⟨pr,cr⟩ av)
    have bz := (matched_mem w closed clock pairs onto each hn ba zv).mpr av
    exact (earlier bz ba) ▸ bz

theorem Witness.finite_tail_limit_value {i a x : V} (hi : i ∈ (ω : V)) :
    LimitValueAt X (finiteTail history n) i a x ↔ LimitValueAt X history (add n i) a x := by
  constructor
  · intro l
    obtain ⟨y,r⟩ := value_exists w closed clock pairs onto each (add_mem_omega n i hn hi) (value_inside l)
    exact (matched_eq w closed clock pairs onto each hn ⟨i,hi,a,l,r⟩).symm ▸ r
  · intro r
    obtain ⟨y,l⟩ := value_exists w closed clock pairs onto (finiteTail_steps hn each) hi (value_inside r)
    exact (matched_eq w closed clock pairs onto each hn ⟨i,hi,a,l,r⟩) ▸ l

theorem Witness.finite_tail_collapsed :
    AmbientCollapsed X (finiteTail history n) = AmbientCollapsed X history := by
  funext x
  apply propext
  obtain ⟨total,onto'⟩ := matched_total w closed clock pairs onto each hn
  constructor
  · intro hx
    obtain ⟨y,h⟩ := total x hx
    have eq := matched_eq w closed clock pairs onto each hn h
    obtain ⟨_,_,_,_,p,_,px⟩ := h
    exact eq.symm ▸ ⟨p,px⟩
  · intro hx
    obtain ⟨y,h⟩ := onto' x hx
    have eq := matched_eq w closed clock pairs onto each hn h
    obtain ⟨_,_,_,⟨p,_,px⟩,_⟩ := h
    exact eq ▸ ⟨p,px⟩

end OpenTuring.Theory.I0.Iteration
