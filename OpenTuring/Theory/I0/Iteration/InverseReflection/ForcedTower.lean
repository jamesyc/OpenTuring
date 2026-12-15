module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Condition
public import OpenTuring.Theory.I0.Iteration.InverseReflection.FormulaHull
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Reserve

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono cumulativeLevel_defines)
open OpenTuring.SetTheory.Forcing OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs OpenTuring.Theory.I0.Iteration
attribute [local instance] stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

set_option maxHeartbeats 800000 in
/-- Reflect a fixed stage test from the first reserve using the
actual supported family constructed from the seed. -/
theorem reflected_test_from_supported_tower [Countable V] {T W C H orbit levels locks cuts names q seed γ : V}
    (height δ : Ordinal V) (high : height.val = H) (below : δ ≤ height)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed height) (lowerClosed : OpenTuring.SetTheory.Rank.SuccClosed δ)
    (rank : W = cumulativeLevel height.val) (power : C = ℘ W) (ωW : (ω : V) ⊆ W) (ωC : (ω : V) ∈ C)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (levelSeq : Seq levels) (levelLen : lh levels = (ω : V))
    (cutSeq : Seq cuts) (cutLen : lh cuts = (ω : V)) (cutSup : δ.val = ⋃ˢ range cuts)
    (cutIn : ∀ n ∈ (ω : V), znth cuts n ∈ δ.val)
    (Co : orbit ∈ C) (values : ∀ i ∈ (ω : V), znth orbit i ∈ H)
    (geometry : ∀ d ∈ (ω : V), IsTransitive (znth levels d) ∧ C ∈ znth levels d ∧
      znth locks d = range (levels ↾ d) ∧ (∀ j ∈ d, znth levels j ∈ znth levels d) ∧
      ∃ q ∈ znth levels (SetTheory.succ d), q ∈ (znth levels d) ^ C ∧ range q = znth levels d)
    (upper : ∀ d ∈ (ω : V), znth levels d ⊆ T)
    (full : ∀ d ∈ (ω : V), ∀ j ∈ (ω : V), d = SetTheory.succ j →
      ∀ live : Nonempty (Domain (fun x y : V => x ∈ y) (znth levels d)),
        letI := live
        (Domain (fun x y : V => x ∈ y) (znth levels d))↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (starts : znth names 0 = q) (namesIn : ∀ n ∈ (ω : V), znth names n ∈ znth levels 2)
    (chartFn : q ∈ (znth levels 1) ^ C) (onto : range q = znth levels 1)
    (tower : SupportedTower W C H orbit levels locks cuts names seed)
    (ωD : (ω : V) ∈ cumulativeLevel δ.val) (γCut : γ ∈ cumulativeLevel (znth cuts 0))
    (cS : C ∈ znth levels 1) (γS : γ ∈ znth levels 1)
    (φ : Formula 2)
    (bad : (lower (locatedStageDef φ) id Empty.elim).eval (OpenTuring.SetTheory.Coding.SetElementarity.domainMem (znth levels 1))
      (![⟨C,cS⟩,⟨γ,γS⟩] : Fin 2 → Domain (fun a b : V => a ∈ b) (znth levels 1))) :
    ∃ ξ : Ordinal V, StageTest φ (℘ (cumulativeLevel δ.val)) γ ξ.val := by
  let S := znth levels (1 : V)
  have one : (1 : V) ∈ (ω : V) := ofNat_mem_ω 1
  have trS : IsTransitive S := (geometry 1 one).1
  let : Nonempty (Domain (fun a b : V => a ∈ b) S) := ⟨⟨C,cS⟩⟩
  let : (Domain (fun a b : V => a ∈ b) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full 1 one 0 zero_mem_ω rfl inferInstance
  obtain ⟨trA,trC,ωA,γA,family,live,functions,fixed,mem,dense⟩ :=
    supported_reflection_family height δ high below closed lowerClosed rank power ωW ωC dc
      levelSeq levelLen cutSeq cutLen cutSup cutIn Co values geometry upper full starts namesIn
      chartFn onto tower ωD γCut trS cS
  exact reflected_stage_test_from_family trA trC trS cS ωA γA γS chartFn live functions fixed mem dense φ bad

set_option maxHeartbeats 800000 in
/-- A reserve record with the original peak action reflects a fixed
test with a packed rank-bounded parameter below the critical point. -/
theorem reflected_test_from_reserve_record [Countable V] {C a θ seed h p g W H orbit κ β γ : V}
    (record : ReserveRecord C a θ seed h p g) (θOrd : IsOrdinal θ) (trC : IsTransitive C)
    (height : Ordinal V) (high : height.val = H) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (rank : W = cumulativeLevel height.val) (power : C = ℘ W)
    (ωW : (ω : V) ⊆ W) (ωC : (ω : V) ∈ C)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (full : ∀ d, (d = p ∨ ∃ n ∈ (ω : V), d = znth h (SetTheory.succ n)) →
      ∀ live : Nonempty (Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C d)),
        letI := live
        (Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C d))↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (peak : CriticalFactor (relativeConstructibleStage C p) κ g)
    (act : FactorAction (value g) W C H orbit ∅ κ)
    (κH : κ ∈ H) (values : ∀ i ∈ (ω : V), znth orbit i ∈ H) (Co : orbit ∈ C)
    (βκ : β ∈ κ) (γβ : γ ∈ cumulativeLevel β) (ωβ : (ω : V) ∈ β) (aOrd : IsOrdinal a) (φ : Formula 2) (bad : StageTest φ C γ a) :
    ∃ δ : Ordinal V, β ∈ δ.val ∧ δ.val ∈ H ∧ OpenTuring.SetTheory.Rank.SuccClosed δ ∧
      ∃ ξ : Ordinal V, StageTest φ (℘ (cumulativeLevel δ.val)) γ ξ.val := by
  let Pk := relativeConstructibleStage C p
  have pC : C ∈ Pk := record.2.2.2.2.1
  have trP := stages_transitive C (θOrd.of_mem record.2.2.2.1).toOrdinal
  have ωP := trP.transitive C pC _ ωC
  have oP := trP.transitive C pC _ Co
  have fullP := full p (.inl rfl) ⟨⟨ω,ωP⟩⟩
  have hOrd : IsOrdinal H := high ▸ height.ordinal
  have heq : height = hOrd.toOrdinal := Ordinal.ext high
  obtain ⟨levels,locks,roots,names,q,qFn,onto,start,sq,len,geometry,rows⟩ := seed_from_reserve_record
    record θOrd trC dc ωP fullP peak act hOrd (heq ▸ closed) (high ▸ rank) power κH values oP βκ
  obtain ⟨δ,βδ,δκ,lowerClosed,cuts,init,cutSq,cutLen,cutSup,cutZero,cutIn,tower⟩ :=
    support_seed_tower peak.1 βκ (fun n hn => (rows n hn).1) (fun n hn => (rows n hn).2)
  have κHeight : κ ∈ height.val := high.symm ▸ κH
  have δH : δ < height := lt_of_le_of_lt δκ (show peak.1.toOrdinal < height from κHeight)
  have ωD : (ω : V) ∈ cumulativeLevel δ.val := OpenTuring.SetTheory.Rank.ordinal_subset_level δ _
    (δ.ordinal.toIsTransitive.transitive _ βδ _ ωβ)
  have one : (1 : V) ∈ (ω : V) := ofNat_mem_ω 1
  let S := znth levels (1 : V)
  have g1 := geometry 1 one
  have chart := (record.2.2.2.2.2.2.2.2.2 0 zero_mem_ω).2.1
  rw [record.2.2.1] at chart
  have sEq : S = relativeConstructibleStage C (znth h 1) := g1.1
  have earlier : relativeConstructibleStage C a ∈ S := by
    rw [sEq]
    exact chart.2.2.2.2.1
  have aIn : a ∈ S := by
    rw [sEq]
    exact chart.2.2.2.1
  have gamma : γ ∈ S := by
    obtain ⟨c,x,hc,hx,holds⟩ := bad
    exact g1.2.1.transitive _ earlier _ (hx ▸ x.property)
  let : Nonempty (Domain (fun a b : V => a ∈ b) S) := ⟨⟨C,g1.2.2.1⟩⟩
  let : (Domain (fun a b : V => a ∈ b) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    stage_zf_of_eq sEq (full _ (.inr ⟨0,zero_mem_ω,rfl⟩)) inferInstance
  let c : Domain (fun a b : V => a ∈ b) S := ⟨C,g1.2.2.1⟩
  let τ : Domain (fun a b : V => a ∈ b) S := ⟨γ,gamma⟩
  have holds := located_stage_in_reserve g1.2.1 φ c τ trC aOrd.toOrdinal aIn bad
  have lowerH := reflected_test_from_supported_tower (T := Pk) height δ high δH.le closed lowerClosed rank power ωW ωC dc
    sq len cutSq cutLen cutSup cutIn Co values
    (fun i hi => by
      have facts := geometry i hi
      exact ⟨facts.2.1,facts.2.2.1,facts.2.2.2.2⟩)
    (fun i hi => (geometry i hi).2.2.2.1)
    (fun d hd j hj eq live => by
      exact stage_zf_of_eq (geometry d hd).1 (full _ (.inr ⟨j,hj,congrArg (znth h) eq⟩)) live)
    start (fun n hn => (rows n hn).2.2.1) qFn onto tower ωD (cutZero.symm ▸ γβ)
    g1.2.2.1 gamma φ holds
  exact ⟨δ,βδ,high ▸ (show δ.val ∈ height.val from δH),lowerClosed,lowerH⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
