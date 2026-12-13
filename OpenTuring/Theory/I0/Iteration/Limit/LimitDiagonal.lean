module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.LimitDescent
public import OpenTuring.Theory.I0.Iteration.Limit.TailCollapse

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Apply the embedding at a finite stage to a representative and read
both its input and its output at that same component of the direct limit. -/
@[expose] def DiagonalAt (X history x y : V) : Prop :=
  ∃ n ∈ (ω : V), ∃ a b, LimitValueAt X history n a x ∧ MapAt X (kpair.π₁ (znth history n)) a b ∧ LimitValueAt X history n b y

def diagonalAtDef : SetTheorySemisentence 4 :=
  “X h x y. ∃ N, !isω N ∧ ∃ n ∈ N, ∃ a b state U, !znth.dfn state h n ∧ !kpair.π₁.dfn U state ∧
    !limitValueAtDef X h n a x ∧ !OpenTuring.Theory.I0.ultrapowerEmbeddingDef X U a b ∧ !limitValueAtDef X h n b y”

theorem diagonalAt_defines : ℒₛₑₜ-relation₄[V] DiagonalAt via diagonalAtDef := by
  have edge : Defined (fun v : Fin 4 → V => MapAt (v 0) (v 1) (v 2) (v 3)) OpenTuring.Theory.I0.ultrapowerEmbeddingDef := by
    refine .mk fun v => ?_
    have env : (![v 0,v 1,v 2,v 3] : Fin 4 → V) = v := by funext i; fin_cases i <;> rfl
    simp only [MapAt,env]
  exact .mk fun v => by simp [diagonalAtDef,DiagonalAt,ω.defined.iff,znth.defined.iff,kpair.π₁.defined.iff,
    limitValueAt_defines.iff,edge.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private def componentEdgeDef : SetTheorySemisentence 5 :=
  “X h n x y. ∃ a b state U, !znth.dfn state h n ∧ !kpair.π₁.dfn U state ∧
    !limitValueAtDef X h n a x ∧ !OpenTuring.Theory.I0.ultrapowerEmbeddingDef X U a b ∧ !limitValueAtDef X h n b y”

private theorem componentEdge_eval (X h n x y : V) : componentEdgeDef.Evalb ![X,h,n,x,y] ↔
    ∃ a b, LimitValueAt X h n a x ∧ MapAt X (kpair.π₁ (znth h n)) a b ∧ LimitValueAt X h n b y := by
  simp [componentEdgeDef,MapAt,znth.defined.iff,kpair.π₁.defined.iff,limitValueAt_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto each

/-- A representative of a diagonal edge can be advanced to any later
component. The successor coherence equation supplies the induction step. -/
theorem Witness.diagonal_at_later {n a b x y : V} (hn : n ∈ (ω : V))
    (left : LimitValueAt X history n a x) (edge : MapAt X (kpair.π₁ (znth history n)) a b)
    (right : LimitValueAt X history n b y) :
    ∀ m ∈ (ω : V), n ⊆ m → ∃ u v, LimitValueAt X history m u x ∧ MapAt X (kpair.π₁ (znth history m)) u v ∧
      LimitValueAt X history m v y := by
  let states := fun i hi => (each i hi).1
  let P (m : V) := n ⊆ m → ∃ u v, LimitValueAt X history m u x ∧ MapAt X (kpair.π₁ (znth history m)) u v ∧
    LimitValueAt X history m v y
  have defP : ℒₛₑₜ-predicate[V] P := by
    let slots : Fin 5 → SetTheorySemiterm V 1 := ![&X,&history,#0,&x,&y]
    have rel : ℒₛₑₜ-predicate[V] (fun m => ∃ u v, LimitValueAt X history m u x ∧
        MapAt X (kpair.π₁ (znth history m)) u v ∧ LimitValueAt X history m v y) := by
      refine ⟨(Rew.embSubsts slots) ▹ componentEdgeDef,fun e => ?_⟩
      rw [Semiformula.eval_embSubsts]
      have sh : Semiterm.val e id ∘ slots = ![X,history,e 0,x,y] := by funext i; fin_cases i <;> rfl
      rw [sh]
      exact componentEdge_eval X history (e 0) x y
    have bound : ℒₛₑₜ-predicate[V] (fun m => n ⊆ m) :=
      letI := (Subset.defined_isSubsetOf (V := V)).to_definable
      DefinableRel.comp (P := Subset) (DefinableFunction.const n) (DefinableFunction.projection 0)
    exact bound.imp rel
  have initial : P n := fun _ => ⟨a,b,left,edge,right⟩
  apply naturalNumber_induction P defP
  · intro before
    have same : n = (0 : V) := subset_antisymm before (by simpa only [zero_def] using empty_subset n)
    exact same ▸ initial (subset_refl n)
  · intro i hi prev after
    rcases natural_below_successor hn hi after with same | before
    · exact same ▸ initial (subset_refl n)
    obtain ⟨u,v,⟨p,ap,cp⟩,uv,⟨q,aq,cq⟩⟩ := prev before
    have inside {d r : V} (h : AmbientLimitAt X history (⟨i,d⟩ₖ : V) r) : RelativeConstructible X d := by
      simpa only [kpair.π₂_kpair] using h.2.nodes.1.2.2
    let j := (states i hi).2.choose_spec
    let v' : ConstructiblePoint X := ⟨v,inside aq⟩
    have jClosed : OpenTuring.SetTheory.Rank.SuccClosed j.heightOrdinal.toOrdinal :=
      (show w.heightOrdinal.toOrdinal = j.heightOrdinal.toOrdinal from Ordinal.ext rfl) ▸ closed
    have adv := (each i hi).2
    have pairAdv : Advances X (⟨kpair.π₁ (znth history i),kpair.π₂ (znth history i)⟩ₖ : V) (znth history (SetTheory.succ i)) :=
      (congrArg (fun z : V => Advances X z (znth history (SetTheory.succ i))) (states i hi).1).mp adv
    exact ⟨v,(j.classMap v').val,
      ⟨p,w.ambient_limit_map_coherent closed clock pairs onto states hi (inside ap) uv ap,cp⟩,
      j.advance_commutes jClosed pairAdv (inside ap) uv (j.classMap_at v'),
      ⟨q,w.ambient_limit_map_coherent closed clock pairs onto states hi v'.property (j.classMap_at v') aq,cq⟩⟩

theorem Witness.diagonal_independent_of_tail {t : V} (ht : t ∈ (ω : V)) (x y : V) :
    DiagonalAt X (finiteTail history t) x y ↔ DiagonalAt X history x y := by
  constructor
  · rintro ⟨n,hn,a,b,first,edge,second⟩
    rw [finiteTail_at _ _ hn] at edge
    exact ⟨_,OpenTuring.OmegaInterpretation.add_mem_omega t n ht hn,a,b,
      (w.finite_tail_limit_value closed clock pairs onto each ht hn).mp first,edge,
      (w.finite_tail_limit_value closed clock pairs onto each ht hn).mp second⟩
  · rintro ⟨n,hn,a,b,first,edge,second⟩
    obtain ⟨u,v,atU,uv,atV⟩ := w.diagonal_at_later closed clock pairs onto each hn first edge second
      _ (OpenTuring.OmegaInterpretation.add_mem_omega t n ht hn) (time_le_add n t hn ht)
    exact ⟨n,hn,u,v,(w.finite_tail_limit_value closed clock pairs onto each ht hn).mpr atU,
      by simpa only [finiteTail_at _ _ hn] using uv,(w.finite_tail_limit_value closed clock pairs onto each ht hn).mpr atV⟩

end OpenTuring.Theory.I0.Iteration
