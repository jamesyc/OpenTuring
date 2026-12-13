module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.LimitDescent

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.FirstOrder.MembershipFragment

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The subset of the carrier specified by a fixed formula over L(X),
with one set parameter. The parameter may encode a finite assignment. -/
private noncomputable def pullbackSet (X : V) (φ : SetTheorySemisentence 2) (p : V) : V :=
  sep X (fun a => InConstructible X φ ![a,p]) (by
    have d : ℒₛₑₜ-relation[V] (fun a b => InConstructible X φ ![a,b]) :=
      (inConstructible_definable X φ).of_iff fun v => by
        change InConstructible X φ ![v 0,v 1] ↔ InConstructible X φ v
        rw [← Matrix.fun_eq_vec_two v]
    exact DefinableRel.comp (P := fun a b => InConstructible X φ ![a,b]) (DefinableFunction.projection 0)
      (DefinableFunction.const p))

private theorem pullback_mem {X a p : V} {φ : SetTheorySemisentence 2} :
    a ∈ pullbackSet X φ p ↔ a ∈ X ∧ InConstructible X φ ![a,p] := mem_sep_iff

private theorem pullbackSet_definable (X : V) (φ : SetTheorySemisentence 2) : ℒₛₑₜ-function₁[V] (pullbackSet X φ) := by
  have d : ℒₛₑₜ-relation[V] (fun a b => InConstructible X φ ![a,b]) :=
    (inConstructible_definable X φ).of_iff fun v => by
      change InConstructible X φ ![v 0,v 1] ↔ InConstructible X φ v
      rw [← Matrix.fun_eq_vec_two v]
  let reads (out p : V) := ∀ z, z ∈ out ↔ z ∈ X ∧ InConstructible X φ ![z,p]
  have rel : ℒₛₑₜ-relation[V] reads := by
    have proj := d.retraction (![0,2] : Fin 2 → Fin 3)
    unfold reads
    definability
  exact rel.of_iff fun v => ⟨fun eq => eq.symm ▸ fun _ => pullback_mem,
    fun h => mem_ext_iff.mpr fun z => (h z).trans pullback_mem.symm⟩

private def sepFormula (φ : SetTheorySemisentence 2) : SetTheorySemisentence 3 :=
  “out C p. ∀ z, z ∈ out ↔ z ∈ C ∧ !φ z p”

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem sepFormula_eval (φ : SetTheorySemisentence 2) (B C p : V) :
    (sepFormula φ).Evalb ![B,C,p] ↔ ∀ z, z ∈ B ↔ z ∈ C ∧ φ.Evalb ![z,p] := by
  simp [sepFormula,← Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem pullback_inside {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (φ : SetTheorySemisentence 2) (p : ConstructiblePoint X) :
    ∃ b : ConstructiblePoint X, b.val = pullbackSet X φ p.val ∧ (sepFormula φ).Evalb ![b,basePoint X,p] := by
  let Point := ConstructiblePoint X
  let args : Fin 2 → SetTheorySemiterm Point 1 := ![#0,&p]
  have d : ℒₛₑₜ-predicate[Point] (fun z => φ.Evalb ![z,p]) := by
    refine ⟨(Rew.embSubsts args) ▹ φ, fun v => ?_⟩
    rw [Semiformula.eval_embSubsts]
    have env : Semiterm.val v id ∘ args = ![v 0,p] := by funext i; fin_cases i <;> rfl
    rw [env]
  let b := sep (basePoint X) (fun z => φ.Evalb ![z,p]) d
  have member (z : Point) : z ∈ b ↔ z ∈ basePoint X ∧ φ.Evalb ![z,p] := mem_sep_iff
  refine ⟨b,mem_ext_iff.mpr (fun z => ?_),(sepFormula_eval φ b _ _).mpr member⟩
  rw [pullback_mem]
  have law (t : Point) : InConstructible X φ ![t.val,p.val] ↔ φ.Evalb ![t,p] := by
    have eq : (fun i : Fin 2 => (![t,p] i).val) = ![t.val,p.val] := by funext i; fin_cases i <;> rfl
    rw [← eq]
    exact inConstructible_iff φ ![t,p]
  constructor
  · intro hb
    let t : Point := ⟨z,class_mem b.property hb⟩
    obtain ⟨hc,truth⟩ := (member t).mp hb
    exact ⟨hc,(law t).mpr truth⟩
  · rintro ⟨hx,truth⟩
    let t : Point := ⟨z,class_mem (base_in_class X) hx⟩
    exact (member t).mpr ⟨hx,(law t).mp truth⟩

/-- If one formula defines all the pullbacks and its parameter advances
with the iteration, the resulting subset is already in the first limit. -/
theorem Witness.subset_from_uniform_definition {height κ W X U graph history square n Y S : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
    (hn : n ∈ (ω : V)) (carrier : LimitValueAt X history n X Y) (subset : S ⊆ Y)
    (φ : SetTheorySemisentence 2) (param : V → V) (defParam : ℒₛₑₜ-function₁[V] param)
    (known : ∀ i ∈ (ω : V), n ⊆ i → RelativeConstructible X (param i))
    (moves : ∀ i ∈ (ω : V), n ⊆ i → MapAt X (kpair.π₁ (znth history i)) (param i) (param (SetTheory.succ i)))
    (defines : ∀ i ∈ (ω : V), n ⊆ i → ∀ a ∈ X, ∀ y, LimitValueAt X history i a y →
      (InConstructible X φ ![a,param i] ↔ y ∈ S)) : AmbientCollapsed X history S := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let F (i : V) := pullbackSet X φ (param i)
  have defF : ℒₛₑₜ-function₁[V] F :=
    letI := pullbackSet_definable X φ
    DefinableFunction₁.comp (F := pullbackSet X φ) defParam
  have values (i : V) (hi : i ∈ (ω : V)) (after : n ⊆ i) := pullback_inside φ (⟨param i,known i hi after⟩ : Point)
  apply w.subset_from_coherent_pullbacks closed clock pairs onto each hn carrier subset F defF
  · intro i hi after
    obtain ⟨b,eq,_⟩ := values i hi after
    change b.val = F i at eq
    exact eq ▸ b.property
  · exact fun a ha => (pullback_mem.mp ha).1
  · intro i hi after
    let j := (each i hi).1.2.choose_spec
    let p : Point := ⟨param i,known i hi after⟩
    have next := ω_succ_closed hi
    have nextAfter : n ⊆ SetTheory.succ i := fun z hz => mem_succ_iff.mpr (.inr (after _ hz))
    let q : Point := ⟨param (SetTheory.succ i),known _ next nextAfter⟩
    obtain ⟨b,left,spec⟩ := values i hi after
    obtain ⟨d,right,spec'⟩ := values _ next nextAfter
    have eq : j.classMap p = q := Subtype.ext (j.classMap_value p _ (moves i hi after))
    have moved := (SetTheoryMap.preserves j.classMap_elementary (sepFormula φ) ![b,C,p]).mp spec
    have args : j.classMap ∘ (![b,C,p] : Fin 3 → Point) = ![j.classMap b,C,q] := by
      funext k; fin_cases k
      · rfl
      · exact j.classMap_carrier
      · exact eq
    rw [args] at moved
    have same : j.classMap b = d := mem_ext_iff.mpr fun z =>
      ((sepFormula_eval φ _ _ _).mp moved z).trans ((sepFormula_eval φ _ _ _).mp spec' z).symm
    change b.val = F i at left
    change d.val = F (SetTheory.succ i) at right
    rw [← left,← right]
    simpa only [same] using j.classMap_at b
  · intro i hi after a ha y atY
    exact (show a ∈ F i ↔ a ∈ X ∧ InConstructible X φ ![a,param i] from pullback_mem).trans
      ((and_iff_right ha).trans (defines i hi after a ha y atY))

end OpenTuring.Theory.I0.Iteration
