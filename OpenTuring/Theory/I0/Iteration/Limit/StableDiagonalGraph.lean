module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.StableHierarchy

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy



variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def restrictedEdgeDef : SetTheorySemisentence 4 :=
  “p C seed D. ∃ a ∈ D, ∃ b ∈ D, !kpair.dfn p a b ∧ !innerDiagonalDef C seed a b”

private theorem restrictedEdge_eval (p C seed D : V) :
    restrictedEdgeDef.Evalb ![p,C,seed,D] ↔ ∃ a ∈ D, ∃ b ∈ D, p = (⟨a,b⟩ₖ : V) ∧ InnerDiagonal C seed a b := by
  simp [restrictedEdgeDef,kpair.defined.iff,innerDiagonal_defines.iff,Matrix.comp_vecCons',Function.comp_def,
    Matrix.vec_single_eq_const]

private def restrictedDiagonalDef : SetTheorySemisentence 4 :=
  “g C seed D. ∀ p, p ∈ g ↔ ∃ a ∈ D, ∃ b ∈ D, !kpair.dfn p a b ∧ !innerDiagonalDef C seed a b”

private theorem restrictedDiagonal_eval (g C seed D : V) : restrictedDiagonalDef.Evalb ![g,C,seed,D] ↔
    ∀ p, p ∈ g ↔ ∃ a ∈ D, ∃ b ∈ D, p = (⟨a,b⟩ₖ : V) ∧ InnerDiagonal C seed a b := by
  simp [restrictedDiagonalDef,kpair.defined.iff,innerDiagonal_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (start : znth history 0 = (⟨U,graph⟩ₖ : V))
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto start each

/-- A set-sized diagonal restriction to a first-limit set is constructible
in the original model and is fixed by all sufficiently late finite maps. -/
theorem Witness.stable_diagonal_restriction {D k : V} (domain : AmbientCollapsed X history D)
    (fn : k ∈ D ^ D) (reads : ∀ a ∈ D, ∀ b, (⟨a,b⟩ₖ : V) ∈ k ↔ DiagonalAt X history a b) :
    RelativeConstructible X k ∧ EventuallyFixed X history k := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let seed (i : V) (hi : i ∈ (ω : V)) : Point := ⟨_,((each i hi).1.2.choose_spec).proper⟩
  obtain ⟨d,hd,_⟩ := (w.inner_limit_model_iff closed clock pairs onto each start D).mp domain
  let data (i : V) (hi : i ∈ (ω : V)) (p : Point) :=
    ∃ a ∈ d, ∃ b ∈ d, p = (⟨a,b⟩ₖ : Point) ∧ InnerDiagonal C (seed i hi) a b
  have meaning (i : V) (hi : i ∈ (ω : V)) (p : Point) : data i hi p ↔ p.val ∈ k := by
    have compare := (w.diagonal_definitions_at_time closed clock pairs onto each hi).2
    constructor
    · rintro ⟨a,ha,b,_,rfl,relation⟩
      rw [class_kpair_val]
      exact (reads a.val (hd ▸ (show a.val ∈ d.val from ha)) b.val).mpr ((compare a b).mp relation)
    · intro hit
      obtain ⟨a,ha,b,hb,eq⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p.val hit)
      have aIn : a ∈ d.val := hd.symm ▸ ha
      have bIn : b ∈ d.val := hd.symm ▸ hb
      let u : Point := ⟨a,class_mem d.property aIn⟩
      let v : Point := ⟨b,class_mem d.property bIn⟩
      exact ⟨u,aIn,v,bIn,Subtype.ext (eq.trans (class_kpair_val u v).symm),
        (compare u v).mpr ((reads a ha b).mp (eq ▸ hit))⟩
  have formula (i : V) (hi : i ∈ (ω : V)) : ℒₛₑₜ-predicate[Point] (data i hi) := by
    let args : Fin 4 → SetTheorySemiterm Point 1 := ![#0,&C,&(seed i hi),&d]
    refine ⟨(Rew.embSubsts args) ▹ restrictedEdgeDef, fun e => ?_⟩
    rw [Semiformula.eval_embSubsts]
    have eq : Semiterm.val e id ∘ args = ![e 0,C,seed i hi,d] := by funext t; fin_cases t <;> rfl
    rw [eq]
    exact restrictedEdge_eval (e 0) C (seed i hi) d
  let K := sep (d ×ˢ d) (data 0 zero_mem_ω) (formula 0 zero_mem_ω)
  have kName : K.val = k := by
    apply mem_ext_iff.mpr
    intro z
    constructor
    · intro hz
      let t : Point := ⟨z,class_mem K.property hz⟩
      have entry : t ∈ K := hz
      exact (meaning 0 zero_mem_ω t).mp (mem_sep_iff.mp entry).2
    · intro hz
      have bounded := subset_prod_of_mem_function fn z hz
      have prodVal : (d ×ˢ d).val = D ×ˢ D := (class_product_val d d).trans (congrArg₂ SetTheory.prod hd hd)
      have inProd : z ∈ (d ×ˢ d).val := prodVal.symm ▸ bounded
      let t : Point := ⟨z,class_mem (d ×ˢ d).property inProd⟩
      exact (mem_sep_iff.mpr ⟨inProd,(meaning 0 zero_mem_ω t).mpr hz⟩ : t ∈ K)
  have law (i : V) (hi : i ∈ (ω : V)) : restrictedDiagonalDef.Evalb ![K,C,seed i hi,d] := by
    apply (restrictedDiagonal_eval _ _ _ _).mpr
    intro p
    change p.val ∈ K.val ↔ data i hi p
    rw [kName]
    exact (meaning i hi p).symm
  have fixes : EventuallyFixed X history K.val := by
    have ds := w.first_limit_point_stable closed clock pairs onto start each domain
    apply ds.mono
    intro i hi atD
    let j := (each i hi).1.2.choose_spec
    have dFixed : j.classMap d = d := Subtype.ext (j.classMap_value d d.val (hd.symm ▸ atD))
    have next := ω_succ_closed hi
    have adv : j.classMap (seed i hi) = seed (SetTheory.succ i) next := Subtype.ext (j.classMap_value _ _ (each i hi).2.2.1)
    have env : j.classMap ∘ (![K,C,seed i hi,d] : Fin 4 → Point) = ![j.classMap K,C,seed (SetTheory.succ i) next,d] := by
      funext t; fin_cases t
      · rfl
      · exact j.classMap_carrier
      · exact adv
      · exact dFixed
    have moved := (SetTheoryMap.preserves j.classMap_elementary restrictedDiagonalDef ![K,C,seed i hi,d]).mp (law i hi)
    rw [env] at moved
    have same : j.classMap K = K := mem_ext_iff.mpr fun t => ((restrictedDiagonal_eval _ _ _ _).mp moved t).trans
      ((restrictedDiagonal_eval _ _ _ _).mp (law _ next) t).symm
    change MapAt X (kpair.π₁ (znth history i)) K.val K.val
    exact (congrArg (fun z : Point => MapAt X (kpair.π₁ (znth history i)) K.val z.val) same).mp (j.classMap_at K)
  exact kName ▸ And.intro K.property fixes

end OpenTuring.Theory.I0.Iteration
