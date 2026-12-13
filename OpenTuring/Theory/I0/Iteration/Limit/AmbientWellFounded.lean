module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.AmbientModel
public import OpenTuring.Theory.I0.Iteration.Limit.BadLevelTransport

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Collapse

open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def FixedOrdinalHull (X history : V) [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (a s : ConstructiblePoint X) : Prop :=
  IsOrdinal a ∧ OrdinalSupport s ∧ FixedByIteration X history a.val ∧ FixedByIteration X history s.val

section Iteration
variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto each

private theorem Witness.no_bad_at_time {n : V} (hn : n ∈ (ω : V)) (point : ConstructiblePoint X) :
    ¬ BadAt X history (⟨n,point.val⟩ₖ : V) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let states := fun k hk => (each k hk).1
  let H (a s : Point) := definableHull (insert s (insert C C)) (relativeConstructibleStage C a)
  let seed (k : V) (hk : k ∈ (ω : V)) : Point := ⟨_,((states k hk).2.choose_spec).proper⟩
  have cover (z : Point) : ∃ a s : Point, FixedOrdinalHull X history a s ∧ z ∈ H a s := by
    obtain ⟨δ,s,fa,seq,finite,ords,fs,member⟩ := w.fixed_ordinal_hulls_cover closed clock pairs onto states z
    let a : Point := ⟨δ,OpenTuring.SetTheory.Classes.ordinal_in_class X δ⟩
    exact ⟨a,s,⟨(TransitiveClass.ordinal_iff a).mpr δ.ordinal,⟨seq,finite,ords⟩,fa.2,fs⟩,member⟩
  intro bad
  obtain ⟨α,x,xLevel,xBad,least⟩ := least_bad_point (x := point) bad
  obtain ⟨m,hm,nm,f,y,atStart,below,yKnown,yBad,points,advances⟩ :=
    w.bad_predecessor_at_later_time closed clock pairs onto states hn x.property xBad
  let target : Point := ⟨y,yKnown⟩
  obtain ⟨a,s,first,xH⟩ := cover x
  obtain ⟨b,t,second,yH⟩ := cover target
  let key (a s : Point) : Point := ⟨a,s⟩ₖ
  let D := ({key a s,key b t} : Point)
  have supported (i p : Point) (h : key i p ∈ D) : FixedOrdinalHull X history i p := by
    rcases mem_insert.mp h with hit | hit
    · obtain ⟨rfl,rfl⟩ := kpair_inj hit
      exact first
    · obtain ⟨rfl,rfl⟩ := kpair_inj (mem_singleton_iff.mp hit)
      exact second
  have fixed : FixedByIteration X history D.val := by
    intro k hk
    let j := (states k hk).2.choose_spec
    have fixedKey (i p : Point) (h : FixedOrdinalHull X history i p) : j.classMap (key i p) = key i p := by
      have image : j.classMap (key i p) = key (j.classMap i) (j.classMap p) :=
        SetTheoryMap.preservesFunction j.classMap_elementary kpair.defined ![i,p]
      rw [image,show j.classMap i = i from Subtype.ext (j.classMap_value i _ (h.2.2.1 k hk)),
        show j.classMap p = p from Subtype.ext (j.classMap_value p _ (h.2.2.2 k hk))]
    have sing : j.classMap ({key b t} : Point) = ({j.classMap (key b t)} : Point) :=
      SetTheoryMap.preservesFunction j.classMap_elementary singleton.defined ![key b t]
    have image : j.classMap D = insert (j.classMap (key a s)) (j.classMap ({key b t} : Point)) :=
      SetTheoryMap.preservesFunction j.classMap_elementary insert.defined ![key a s,({key b t} : Point)]
    have eq : j.classMap D = D := by rw [image,sing,fixedKey a s first,fixedKey b t second]
    simpa only [eq] using j.classMap_at D
  have test (k : V) (hk : k ∈ (ω : V)) (i p z : Point) (h : FixedOrdinalHull X history i p) (member : z ∈ H i p) :
      HullBad C (seed k hk) i p z ↔ BadAt X history (⟨k,z.val⟩ₖ : V) :=
    w.hull_bad_at_time closed clock pairs onto each hk ((states k hk).2.choose_spec) i p z h.1 h.2.1 h.2.2.1 h.2.2.2 member
  have firstLevel : LeastBadHullLevel C (seed n hn) D α.val := by
    refine ⟨α.ordinal,⟨a,s,mem_insert.mpr (.inl rfl),x,xLevel,xH,(test n hn a s x first xH).mpr xBad⟩,?_⟩
    intro u hu occurrence
    obtain ⟨i,p,hd,z,zLevel,zH,found⟩ := occurrence
    exact least u hu z zLevel ((test n hn i p z (supported i p hd) zH).mp found)
  have startMember : (⟨znth f n,points n hn⟩ : Point) ∈ cumulativeLevel α.val := by
    have name : (⟨znth f n,points n hn⟩ : Point) = x := Subtype.ext atStart
    rwa [name]
  obtain ⟨l,leastLater,finalMember⟩ := transport_bad_level each hn D fixed points advances α.val firstLevel startMember m hm nm
  obtain ⟨u,hu,bounded⟩ := (mem_cumulativeLevel leastLater.1.toOrdinal).mp finalMember
  have small : target ∈ cumulativeLevel u := bounded target below
  exact leastLater.2.2 u hu ⟨b,t,mem_insert.mpr (.inr (mem_singleton_iff.mpr rfl)),target,small,yH,
    (test m hm b t target second yH).mpr yBad⟩

/-- The first full direct limit is internally well-founded. A minimal
bad cumulative level would move to a least level at a later time despite
having a bad member in a strictly smaller level there. -/
theorem Witness.ambient_limit_wellFounded (A : V) (nodes : ∀ p ∈ A, AmbientLimitNode X history p) :
    InternallyWellFounded A (AmbientCompare (fun a b : V => a ∈ b) X history) := by
  intro B sub nonempty
  by_contra none
  obtain ⟨p,hp⟩ := nonempty.nonempty
  have bad : AmbientBadPoint X history p := by
    refine ⟨B,hp,fun q hq => nodes q (sub q hq),fun q hq => ?_⟩
    by_contra noPredecessor
    exact none ⟨q,hq,fun r hr edge => noPredecessor ⟨r,hr,edge⟩⟩
  have pNode := nodes p (sub p hp)
  obtain ⟨shape,hn,known⟩ := pNode.1
  let x : ConstructiblePoint X := ⟨kpair.π₂ p,known⟩
  have atP := w.ambient_limit_reads_self closed clock pairs onto (fun k hk => (each k hk).1) pNode
  exact w.no_bad_at_time closed clock pairs onto each hn x ⟨p,(congrArg (fun q : V => AmbientLimitAt X history q p) shape).mp atP,bad⟩

end Iteration
end OpenTuring.Theory.I0.Iteration
