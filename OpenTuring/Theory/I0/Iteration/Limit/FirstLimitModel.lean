module
public import OpenTuring.Theory.I0.Iteration.Limit.AmbientWellFounded

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Collapse
open OpenTuring.FirstOrder.MembershipFragment (Formula)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
@[expose] def LimitValueAt (X history n a x : V) : Prop :=
  ∃ p, AmbientLimitAt X history (⟨n,a⟩ₖ : V) p ∧ AmbientCollapseAt X history p x

def limitValueAtDef : SetTheorySemisentence 5 :=
  “X history n a x. ∃ pair p, !kpair.dfn pair n a ∧ !ambientLimitAtDef X history pair p ∧ !ambientCollapseAtDef X history p x”

theorem limitValueAt_defines : Defined (fun v : Fin 5 → V => LimitValueAt (v 0) (v 1) (v 2) (v 3) (v 4)) limitValueAtDef :=
  .mk fun v => by simp [limitValueAtDef,LimitValueAt,kpair.defined.iff,ambientLimitAt_defines.iff,
    ambientCollapseAt_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem limitValueAt_definable (X history n : V) : ℒₛₑₜ-relation[V] (LimitValueAt X history n) := by
  let args : Fin 5 → SetTheorySemiterm V 2 := ![&X,&history,&n,#0,#1]
  refine ⟨(Rew.embSubsts args) ▹ limitValueAtDef,fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have eq : Semiterm.val v id ∘ args = ![X,history,n,v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [eq]
  simpa [Semiformula.Evalb.eq_1] using (limitValueAt_defines (V := V)).iff ![X,history,n,v 0,v 1]

section Iteration
variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto each

theorem Witness.first_limit_elementary {n : V} (hn : n ∈ (ω : V)) :
    ∃ j : ConstructiblePoint X → Subtype (AmbientCollapsed X history),
      (∀ a x, LimitValueAt X history n a.val x ↔ x = (j a).val) ∧
      ∀ {k : Nat} (φ : Formula k) (v : Fin k → ConstructiblePoint X),
        φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) v ↔ φ.eval (· ∈ ·) (j ∘ v) := by
  let Point := ConstructiblePoint X
  let states := fun i hi => (each i hi).1
  have wf := w.ambient_limit_wellFounded closed clock pairs onto each
  obtain ⟨c,collapse,mem⟩ := w.ambient_collapse_equiv closed clock pairs onto states wf
  let unique (a : Point) := w.ambient_limit_map_at closed clock pairs onto states hn a.property
  let rep (a : Point) : AmbientLimitPoint X history :=
    ⟨Classical.choose (unique a),(Classical.choose_spec (unique a)).1.1⟩
  have atRep (a : Point) : AmbientLimitAt X history (⟨n,a.val⟩ₖ : V) (rep a).val := (Classical.choose_spec (unique a)).1
  refine ⟨c ∘ rep,fun a x => ?_,fun φ v => ?_⟩
  · constructor
    · rintro ⟨p,hit,atX⟩
      have eq := (unique a).unique hit (atRep a)
      exact (w.ambient_collapseAt_exists_unique closed clock pairs onto states wf (rep a).property).unique (eq ▸ atX) (collapse (rep a))
    · rintro rfl
      exact ⟨_,atRep a,collapse (rep a)⟩
  · exact (w.ambient_limit_eval_iff closed clock pairs onto states φ n hn v (rep ∘ v) (fun i => atRep (v i))).trans
      (Formula.eval_equiv c (ambientLimitMem X history) (· ∈ ·) mem φ (rep ∘ v))

theorem Witness.first_limit_ordinals (α : Ordinal V) : AmbientCollapsed X history α.val := by
  letI := class_zf X
  obtain ⟨j,graph,elementary⟩ := w.first_limit_elementary closed clock pairs onto each zero_mem_ω
  exact elementary_class_contains_ordinals (limitValueAt_definable X history 0) j graph elementary α

end Iteration
end OpenTuring.Theory.I0.Iteration
