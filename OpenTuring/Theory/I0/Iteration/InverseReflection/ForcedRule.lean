module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.ForcedDecode
public import OpenTuring.SetTheory.Forcing.CheckEmbedding

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Forcing OpenTuring.SetTheory.Forcing.RankForcing OpenTuring.SetTheory.Graphs OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.RelativeHierarchy RankGround
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

set_option maxHeartbeats 850000 in
theorem forcedRule_sound {Q o one p γ : V} (laws : Iteration.OrderLaws Q o one)
    (G : GroundGeneric Q (Refines o)) (hp : G.holds p)
    (δ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed δ)
    (yes : forcedRuleDef.Evalb ![℘ (cumulativeLevel δ.val),packedPrefix Q o p (checkName one γ)]) :
    letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
    let j := check laws.2.1 G laws.1 one
    let D := cumulativeLevel (j δ.val)
    ∃ r, ¬SolvesTable D (℘ D) (j γ) r := by
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let N := genericNameModel laws.2.1 G laws.1
  let C := ℘ (cumulativeLevel δ.val)
  obtain ⟨v,hv⟩ := (forcedRule_witness C (packedPrefix Q o p (checkName one γ))).mp yes
  let W := v 6
  let h := v 7
  let l := v 8
  let f := v 9
  let B := v 10
  let wn := v 11
  let names := v 12
  let cn := v 13
  let S := v 14
  let R := v 15
  let cert := v 16
  let bad := v 17
  have vec : (![v 0,v 1,v 2,v 3,v 4,v 5,W,h,l,f,B,wn,names,cn,S,R,cert,bad] : Fin 18 → V) = v := by
    funext i; fin_cases i <;> rfl
  rw [← vec] at hv
  obtain ⟨packed,left,right,_,union,ord,hW,ordW,qW,lEq,ledger,edge,wEq,namesLo,namesHi,cEq,tr,wnS,cnS,gS,rS,eqR,rCert,only,force⟩ :=
    (forcedRuleMatrix_eval C (packedPrefix Q o p (checkName one γ)) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      W h l f B wn names cn S R cert bad).mp hv
  have pair1 := kpair_inj packed
  have pair2 := kpair_inj (pair1.1.trans left)
  have pair3 := kpair_inj (pair1.2.trans right)
  have wp : W = cumulativeLevel δ.val := union.trans (RelativeSetOperations.union_power _)
  have same : h = δ.val := by
    apply SetTheory.subset_antisymm
    · intro b hb
      let ordB : Ordinal V := ⟨b,ord.of_mem hb⟩
      have mem : b ∈ W := hW b hb
      rw [wp] at mem
      exact (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff ordB δ).mp mem
    · intro b hb
      exact ordW b (wp.symm ▸ OpenTuring.SetTheory.Rank.ordinal_subset_level δ b hb) (δ.ordinal.of_mem hb)
  have lSame : l = δ.succ.val := lEq.trans (congrArg SetTheory.succ same)
  have ledger' : RankNameLedger (cumulativeLevel δ.val) C Q h δ.succ.val f := by
    rw [← wp,pair2.1,← lSame]
    exact ledger
  have edge' : (⟨h,B⟩ₖ : V) ∈ f := edge
  letI := IsFunction.of_mem ledger'.1
  have hIn : h ∈ δ.succ.val := same.symm ▸ δ.lt_succ
  have Bval := value_of_entry edge'
  have BC := (mem_of_mem_functions ledger'.1 edge').2
  have qBound : Q ⊆ cumulativeLevel δ.val := by rw [pair2.1,← wp]; exact qW
  have wEq' : wn = value f h ×ˢ Q := by rw [Bval, pair2.1]; exact wEq
  have wSub : wn ⊆ cumulativeLevel δ.val := by
    rw [wEq,← pair2.1]
    intro t ht
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod_iff.mp ht
    exact pair_at_limit δ closed ((mem_power_iff.mp BC) u hu) (qBound v hv)
  have namePower : names = ℘ wn := by
    apply mem_ext_iff.mpr
    exact fun x => ⟨fun hx => mem_power_iff.mpr (namesLo x hx).2,
      fun hx => namesHi x (mem_power_iff.mpr (subset_trans (mem_power_iff.mp hx) wSub)) (mem_power_iff.mp hx)⟩
  have cEq' : cn = ℘ wn ×ˢ Q := by rw [← namePower,pair2.1]; exact cEq
  have cCert : cert = ({R} : V) := by
    apply mem_ext_iff.mpr
    exact fun x => ⟨fun hx => mem_singleton_iff.mpr (only x hx),fun hx => (mem_singleton_iff.mp hx).symm ▸ rCert⟩
  have exactR : ExactTable S Q o R := (exactTable_eval tr).mp (by simpa only [pair2.1.symm,pair2.2.symm] using eqR)
  have read : HoldsWith S Q o R p badTableFormula ![wn,cn,checkName one γ,bad] := by
    unfold HoldsWith
    rw [← cCert,pair2.1,pair2.2,pair3.1,pair3.2]
    exact force
  have entries (i : Fin 4) : (![wn,cn,checkName one γ,bad] : Fin 4 → V) i ∈ S := by
    have χS : checkName one γ ∈ S := pair3.2.symm ▸ gS
    exact Fin.cases wnS (Fin.cases cnS (Fin.cases χS (Fin.cases rS (fun j => j.elim0)))) i
  have lower := bad_table_ledger_sound (h := h) laws G δ same closed qBound ledger' tr exactR hp wn wEq' cn cEq' entries read
  exact ⟨N.val bad,same ▸ lower⟩

theorem forcedRule_of_failure {Q o one γ : V} (laws : Iteration.OrderLaws Q o one)
    (G : GroundGeneric Q (Refines o)) (h : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed h)
    (qW : Q ⊆ cumulativeLevel h.val)
    (supply : ∀ b ∈ h.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < h ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q ∈ cumulativeLevel μ.val)
    (failure :
      letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
      let j := check laws.2.1 G laws.1 one
      let D := cumulativeLevel (j h.val)
      ∃ r, ¬SolvesTable D (℘ D) (j γ) r) :
    ∃ p, G.holds p ∧ forcedRuleDef.Evalb ![℘ (cumulativeLevel h.val),packedPrefix Q o p (checkName one γ)] := by
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let N := genericNameModel laws.2.1 G laws.1
  let j := check laws.2.1 G laws.1 one
  let W := cumulativeLevel h.val
  let C := ℘ W
  let B := rankNames Q h.val
  have bounds := lower_rank_name_bounds h closed supply
  obtain ⟨f,lf⟩ := rankNameLedger_exists W Q h (fun a ha => bounds a (mem_succ_iff.mpr (.inr ha))) (bounds h.val h.lt_succ)
  have top := function_value_entry lf.1 h.lt_succ
  have bEq := rankNameLedger_correct h rfl (OpenTuring.SetTheory.Rank.level_transitive h) qW
    (fun x hx y hy => pair_at_limit h closed hx hy) lf _ h.lt_succ
  have edge : (⟨h.val,B⟩ₖ : V) ∈ f := by
    change (⟨h.val,rankNames Q h.val⟩ₖ : V) ∈ f
    rw [← bEq]
    exact top
  let wn := B ×ˢ Q
  let cn := ℘ wn ×ˢ Q
  have wVal : N.val wn = cumulativeLevel (j h.val) :=
    rankNames_value laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2 h
  have cVal : N.val cn = ℘ (cumulativeLevel (j h.val)) := (N.full_power_name B).trans (congrArg (fun x => ℘ x) wVal)
  obtain ⟨r,fail⟩ := failure
  obtain ⟨bad,rfl⟩ := N.onto r
  let χ := checkName one γ
  let A := ({wn,cn,χ,bad} : V)
  let S := TransitiveClosure.transClosure A
  have tr : IsTransitive S := TransitiveClosure.isTransitive_transClosure
  let args : Fin 4 → Domain (fun x y : V => x ∈ y) S :=
    ![⟨wn,TransitiveClosure.self_subset_transClosure _ (by simp [A])⟩,⟨cn,TransitiveClosure.self_subset_transClosure _ (by simp [A])⟩,
      ⟨χ,TransitiveClosure.self_subset_transClosure _ (by simp [A])⟩,⟨bad,TransitiveClosure.self_subset_transClosure _ (by simp [A])⟩]
  have test : ¬SolvesTable (N.val wn) (N.val cn) (N.val χ) (N.val bad) := by
    rw [wVal,cVal]
    exact fail
  obtain ⟨p,hp,truth⟩ := (bad_table_pool_truth laws G tr args).mp test
  obtain ⟨R,exactR⟩ := exactTable_exists S Q o tr
  have good : HoldsWith S Q o R p badTableFormula ![wn,cn,χ,bad] := by
    have fit (i : Fin 4) : (![wn,cn,χ,bad] : Fin 4 → V) i ∈ S :=
      Fin.cases (args 0).property (Fin.cases (args 1).property
        (Fin.cases (args 2).property (Fin.cases (args 3).property (fun j => j.elim0)))) i
    have same : Subtype.val ∘ args = ![wn,cn,χ,bad] := by funext i; fin_cases i <;> rfl
    exact (holdsWith_iff tr exactR badTableFormula _ fit (G.condition _ hp)).mpr (same ▸ truth)
  have wSub : wn ⊆ W := by
    intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp ht
    exact pair_at_limit h closed (bounds h.val h.lt_succ x hx) (qW y hy)
  refine ⟨p,hp,(forcedRule_witness C (packedPrefix Q o p χ)).mpr ⟨
    ![⟨Q,o⟩ₖ,⟨p,χ⟩ₖ,Q,o,p,χ,W,h.val,h.succ.val,f,B,wn,℘ wn,cn,S,R,({R} : V),bad],?_⟩⟩
  apply (forcedRuleMatrix_eval C (packedPrefix Q o p χ) _ _ Q o p χ W h.val h.succ.val f B wn (℘ wn) cn S R {R} bad).mpr
  refine ⟨rfl,rfl,rfl,G.condition _ hp,(RelativeSetOperations.union_power W).symm,h.ordinal,OpenTuring.SetTheory.Rank.ordinal_subset_level h,
    fun x hx ox => (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff ox.toOrdinal h).mp hx,qW,rfl,lf,edge,rfl,?_,?_,rfl,
    tr,(args 0).property,(args 1).property,(args 2).property,(args 3).property,
    (exactTable_eval tr).mpr exactR,mem_singleton_iff.mpr rfl,fun _ ha => mem_singleton_iff.mp ha,good⟩
  · intro x hx
    exact ⟨mem_power_iff.mpr (subset_trans (mem_power_iff.mp hx) wSub),mem_power_iff.mp hx⟩
  · intro x _ sub
    exact mem_power_iff.mpr sub

end OpenTuring.Theory.I0.Iteration.InverseReflection
