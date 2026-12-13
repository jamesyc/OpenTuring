module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.Theory.I0.Iteration.InverseReflection.TailRoots

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs OpenTuring.Theory.I0.Iteration
attribute [local instance] stageSetStructure

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Decode the former row on its actual reserve domain. A chart in that
reserve suffices to produce the replacement row with a chosen preimage. -/
theorem tail_root_supply {S g W C h orbit lock d q κ β tests B : V}
    (tr : IsTransitive S) (om : (ω : V) ∈ S)
    (full : letI : Nonempty (Domain (fun x y : V => x ∈ y) S) := ⟨⟨ω,om⟩⟩;
      (Domain (fun x y : V => x ∈ y) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (old : CriticalFactor S κ g) (action : FactorAction (value g) W C h orbit lock κ)
    (dS : d ∈ S) (fixed : value g d = d) (lockS : lock ∈ S) (lockFix : value g lock = lock)
    (hOrd : IsOrdinal h) (closed : OpenTuring.SetTheory.Rank.SuccClosed hOrd.toOrdinal) (rank : W = cumulativeLevel h) (power : C = ℘ W)
    (κh : κ ∈ h) (values : ∀ i ∈ (ω : V), znth orbit i ∈ h) (orbitS : orbit ∈ S)
    (qS : q ∈ S) (fn : q ∈ d ^ C) (onto : range q = d) (td : IsTransitive d)
    (wIn : W ∈ d) (cIn : C ∈ d) (hIn : h ∈ d) (lockIn : lock ⊆ d)
    (below : β ∈ κ) (testsIn : tests ∈ d) (seq : Seq tests) (bIn : B ∈ d) :
    ∃ c k, TailRootRow W C h orbit lock d g κ β tests c k ∧ ∃ a ∈ d, value k a = B := by
  let P (x : V) := x ∈ S
  letI : TransitiveClass P := ⟨fun ha hb => tr.transitive _ ha _ hb,by unfold P; definability⟩
  letI : TransitiveClass.ContainsOmega P := ⟨om⟩
  letI : Nonempty (Subtype P) := ⟨⟨d,dS⟩⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  let name (x : V) (hx : x ∈ S) : Subtype P := ⟨x,hx⟩
  have ds := tr.transitive d dS
  have κS := ds κ (td.transitive h hIn κ κh)
  let w := name W (ds W wIn)
  let z := name C (ds C cIn)
  let D := name d dS
  let Q := name q qS
  obtain ⟨j,graph,elem⟩ := old.2.2.1.decoded_elementary
  have read (x : Subtype P) : (j x).val = value g x.val :=
    (graph.at_iff x _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry old.2.1 x.property))
  have cz := (reserve_rank_geometry hOrd.toOrdinal w z rank power).1
  have chart : Q ∈ D ^ (℘ w) := cz ▸ (class_function_iff Q z D).mpr fn
  have nat (i : Subtype P) (hi : i ∈ (ω : Subtype P)) : j i = i := by
    have time : i.val ∈ (ω : V) := TransitiveClass.omega_val (TransitiveClass.ContainsOmega.omega_mem (P := P)) ▸
      (show i.val ∈ (ω : Subtype P).val from hi)
    exact Subtype.ext ((graph.at_iff i i.val).mp (fixes_natural_ordinals tr old.2.2.1 i.val time i.property))
  obtain ⟨c,ck,k,bc,crit,jump,square,policy,hit,agree⟩ := refine_at_reserve (P := P) (fun _ => Iff.rfl) j elem
    w z (name h (ds h hIn)) (name orbit orbitS) (name lock lockS) D Q (name κ κS)
    (name β (tr.transitive κ κS β below)) (name tests (ds tests testsIn)) (name B (ds B bIn)) old action read
    (Subtype.ext ((read D).trans fixed)) (Subtype.ext ((read _).trans lockFix)) rank power hOrd closed κh values nat chart
    (Subtype.ext ((class_range_val Q).trans onto)) td wIn cIn hIn lockIn below testsIn ((class_seq_iff _).mpr seq) bIn
  exact ⟨c,k,⟨ck,bc,crit,jump,square,policy,agree⟩,hit⟩

/-- Refine a whole tail, taking each root one reserve below its old
row. The choices preserve the prescribed tests and supply a backward
sequence through the refined rows. -/
theorem refine_reserve_tail {T W C h orbit oldStages oldRows caps stages locks X tests bounds q : V}
    (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (hOrd : IsOrdinal h) (closed : OpenTuring.SetTheory.Rank.SuccClosed hOrd.toOrdinal)
    (rank : W = cumulativeLevel h) (power : C = ℘ W)
    (values : ∀ i ∈ (ω : V), znth orbit i ∈ h) (qX : q ∈ X)
    (cutMono : ∀ n ∈ (ω : V), znth caps n ⊆ znth caps (SetTheory.succ n))
    (boundsIn : ∀ n ∈ (ω : V), znth bounds n ∈ znth caps n)
    (reserve : ∀ n ∈ (ω : V),
      let S := znth oldStages n
      let g := znth oldRows n
      let κ := znth caps n
      let d := znth stages n
      let lock := znth locks n
      ∃ (tr : IsTransitive S) (om : (ω : V) ∈ S),
        (letI : Nonempty (Domain (fun x y : V => x ∈ y) S) := ⟨⟨ω,om⟩⟩;
          (Domain (fun x y : V => x ∈ y) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧
        S ⊆ T ∧ CriticalFactor S κ g ∧ κ ∈ h ∧ orbit ∈ S ∧
        d ∈ S ∧ value g d = d ∧ IsTransitive d ∧
        lock ∈ S ∧ value g lock = lock ∧ lock ⊆ d ∧ X ∈ lock ∧
        W ∈ d ∧ C ∈ d ∧ h ∈ d ∧ znth tests n ∈ d ∧ Seq (znth tests n) ∧ FactorAction (value g) W C h orbit lock κ ∧
        ∃ chart ∈ S, chart ∈ d ^ C ∧ range chart = d) :
    ∃ rows past, znth past 0 = q ∧ ∀ n ∈ (ω : V),
      let r := znth rows n
      TailRootRow W C h orbit (znth locks n) (znth stages n) (znth oldRows n) (znth caps n)
        (znth bounds n) (znth tests n) (kpair.π₁ r) (kpair.π₂ r) ∧
      znth past n ∈ X ∧ value (kpair.π₂ r) (znth past (SetTheory.succ n)) = znth past n ∧
      kpair.π₁ r ∈ kpair.π₁ (znth rows (SetTheory.succ n)) := by
  refine choose_reserve_tail (top := T) dc qX ?_ ?_ ?_ cutMono boundsIn ?_
  · intro n hn
    obtain ⟨tr,_,_,sub,_,κh,_,dS,_,_,_,_,lIn,xLock,_⟩ := reserve n hn
    exact ⟨subset_trans (tr.transitive _ dS) sub,lIn _ xLock,hOrd.toIsTransitive.transitive _ κh⟩
  · intro n hn
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,xLock,_⟩ := reserve n hn
    exact xLock
  · intro n hn
    obtain ⟨_,_,_,_,factor,_⟩ := reserve n hn
    exact factor.1
  · intro n hn b bCap x xX
    obtain ⟨tr,om,full,_,old,κh,orbitS,dS,dFix,td,lS,lFix,lIn,xLock,wIn,cIn,hIn,testIn,seq,action,chart,qS,fn,onto⟩ := reserve n hn
    exact tail_root_supply tr om full old action dS dFix lS lFix hOrd closed rank power κh values orbitS qS fn onto
      td wIn cIn hIn lIn bCap testIn seq (td.transitive X (lIn _ xLock) x xX)

/-- Build the initial reserve tower by repeatedly taking roots of the
same peak map. The chart payload is threaded backwards while the
critical points grow, even at nonstandard internal times. -/
theorem seed_reserve_tower {S g W C h orbit stages locks X q κ β : V}
    (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (tr : IsTransitive S) (om : (ω : V) ∈ S)
    (full : letI : Nonempty (Domain (fun x y : V => x ∈ y) S) := ⟨⟨ω,om⟩⟩;
      (Domain (fun x y : V => x ∈ y) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (old : CriticalFactor S κ g)
    (hOrd : IsOrdinal h) (closed : OpenTuring.SetTheory.Rank.SuccClosed hOrd.toOrdinal)
    (rank : W = cumulativeLevel h) (power : C = ℘ W)
    (κh : κ ∈ h) (values : ∀ i ∈ (ω : V), znth orbit i ∈ h) (orbitS : orbit ∈ S)
    (βκ : β ∈ κ) (qX : q ∈ X)
    (reserve : ∀ n ∈ (ω : V), let d := znth stages n; let lock := znth locks n
      d ∈ S ∧ value g d = d ∧ IsTransitive d ∧
      lock ∈ S ∧ value g lock = lock ∧ lock ⊆ d ∧ X ∈ lock ∧
      W ∈ d ∧ C ∈ d ∧ h ∈ d ∧ (∅ : V) ∈ d ∧ FactorAction (value g) W C h orbit lock κ ∧
      ∃ chart ∈ S, chart ∈ d ^ C ∧ range chart = d) :
    ∃ rows charts, znth charts 0 = q ∧ ∀ n ∈ (ω : V),
      let r := znth rows n
      TailRootRow W C h orbit (znth locks n) (znth stages n) g κ β ∅ (kpair.π₁ r) (kpair.π₂ r) ∧
      znth charts n ∈ X ∧ value (kpair.π₂ r) (znth charts (SetTheory.succ n)) = znth charts n ∧
      kpair.π₁ r ∈ kpair.π₁ (znth rows (SetTheory.succ n)) := by
  obtain ⟨oldStages,_,_,stageAt⟩ := sequence_of_natural_function (fun _ => S) (DefinableFunction.const S)
  obtain ⟨oldRows,_,_,oldAt⟩ := sequence_of_natural_function (fun _ => g) (DefinableFunction.const g)
  obtain ⟨caps,_,_,capAt⟩ := sequence_of_natural_function (fun _ => κ) (DefinableFunction.const κ)
  obtain ⟨lower,_,_,lowerAt⟩ := sequence_of_natural_function (fun _ => β) (DefinableFunction.const β)
  obtain ⟨tests,_,_,testsAt⟩ := sequence_of_natural_function (fun _ => (∅ : V)) (DefinableFunction.const ∅)
  obtain ⟨rows,charts,start,read⟩ := refine_reserve_tail
    (T := S) (orbit := orbit) (locks := locks) (stages := stages) (oldStages := oldStages)
    (oldRows := oldRows) (caps := caps) (bounds := lower) (tests := tests)
    dc hOrd closed rank power values qX
    (fun n hn => by rw [capAt n hn,capAt _ (ω_succ_closed hn)])
    (fun n hn => by rw [lowerAt n hn,capAt n hn]; exact βκ)
    (fun n hn => by
      dsimp only
      rw [stageAt n hn,oldAt n hn,capAt n hn,testsAt n hn]
      obtain ⟨dS,dFix,td,lS,lFix,lIn,xLock,wIn,cIn,hIn,emptyIn,action,chart⟩ := reserve n hn
      exact ⟨tr,om,full,subset_refl _,old,κh,orbitS,dS,dFix,td,lS,lFix,lIn,xLock,wIn,cIn,hIn,emptyIn,by simp,action,chart⟩)
  refine ⟨rows,charts,start,fun n hn => ?_⟩
  simpa only [oldAt n hn,capAt n hn,lowerAt n hn,testsAt n hn] using read n hn

end OpenTuring.Theory.I0.Iteration.InverseReflection
