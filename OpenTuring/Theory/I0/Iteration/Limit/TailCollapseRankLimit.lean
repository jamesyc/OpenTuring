module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.DiagonalEmbedding
public import OpenTuring.Theory.I0.Iteration.Limit.TailCollapseRankMap

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.FirstOrder.MembershipFragment
open OpenTuring.FirstOrder.MembershipFragment (Formula Elementary)

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def successorRank : SetTheorySemisentence 1 :=
  “Y. ∃ a b, !IsOrdinal.dfn a ∧ !succ.dfn b a ∧ !cumulativeLevelDef Y b”

private theorem successorRank_iff (x : V) :
    successorRank.Evalb ![x] ↔ ∃ a : Ordinal V, x = cumulativeLevel (a.succ : V) := by
  simp [successorRank,IsOrdinal.defined.iff,succ.defined.iff,cumulativeLevel_defines.iff,Matrix.comp_vecCons',
    Matrix.vec_single_eq_const,Function.comp_def,-Subtype.exists]
  exact ⟨fun ⟨a,ord,eq⟩ => ⟨ord.toOrdinal,eq⟩,fun ⟨a,eq⟩ => ⟨a.val,a.ordinal,eq⟩⟩

/-- At the first limit the diagonal fixes the image carrier, moves the
image of the critical point, and restricts to a coded rank embedding in
the extension as soon as the carrier power is preserved there. -/
theorem Witness.first_limit_rank_extension {height κ W X U graph history square Y : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
    (start : znth history 0 = (⟨U,graph⟩ₖ : V)) (carrier : LimitValueAt X history 0 X Y)
    (ident : ∀ x, AmbientCollapsed X history x ↔ RelativeConstructible Y x) :
    letI := class_zf Y
    ∃ k ∈ (℘ (basePoint Y)).val ^ (℘ (basePoint Y)).val,
      (∀ x ∈ (℘ (basePoint Y)).val, ∀ y, At (fun a b : V => a ∈ b) k x y ↔ DiagonalAt X history x y) ∧
      ((∀ a ⊆ Y, RelativeConstructible (extensionBase Y k) a → RelativeConstructible Y a) →
        letI := class_zf (extensionBase Y k)
        (ExtendedPoint Y k)↓[ℒₛₑₜ] ⊧ RankStatement.rankEmbeddingSentence) := by
  letI := class_zf X
  letI := class_zf Y
  let C := basePoint X
  let D := basePoint Y
  have classes : AmbientCollapsed X history = RelativeConstructible Y := funext fun x => propext (ident x)
  let maps (P : V → Prop) :=
    (∃ f : ConstructiblePoint X → Subtype P,
      (∀ a x, LimitValueAt X history 0 a.val x ↔ x = (f a).val) ∧
      ∀ {k : Nat} (φ : Formula k) (v : Fin k → ConstructiblePoint X), φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) v ↔
        φ.eval (fun a b : Subtype P => a.val ∈ b.val) (f ∘ v)) ∧
    ∃ j : Subtype P → Subtype P, Elementary (fun a b : Subtype P => a.val ∈ b.val) j ∧
      ∀ x y, DiagonalAt X history x.val y ↔ y = (j x).val
  have original : maps (AmbientCollapsed X history) :=
    ⟨w.first_limit_elementary closed clock pairs onto each zero_mem_ω,w.diagonal_elementary closed clock pairs onto each⟩
  obtain ⟨⟨f,legs,elementary⟩,j,J,reads⟩ := (classes ▸ original : maps (RelativeConstructible Y))
  have image : f C = D := Subtype.ext ((legs C Y).mp carrier).symm
  have one (φ : SetTheorySemisentence 1) : φ.Evalb ![C] ↔ φ.Evalb ![D] := by
    have source := lower_eval φ id Empty.elim ![C]
    have target := lower_eval φ id Empty.elim ![D]
    have step := elementary (lower φ id Empty.elim) ![C]
    have mapped : f ∘ (![C] : Fin 1 → ConstructiblePoint X) = ![D] := by
      funext i
      exact Fin.cases image (fun q => q.elim0) i
    rw [mapped] at step
    change (lower φ id Empty.elim).eval (fun x y : ConstructiblePoint X => x ∈ y) ![C] ↔
      (lower φ id Empty.elim).eval (fun x y : ConstructiblePoint Y => x ∈ y) ![D] at step
    exact (by simpa only [Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using source :
      _ ↔ φ.Evalb ![C]).symm.trans (step.trans (by
        simpa only [Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using target))
  let γ := w.heightOrdinal.toOrdinal
  let idx : ConstructiblePoint X := ⟨γ,OpenTuring.SetTheory.Classes.ordinal_in_class X γ⟩
  let β := ((TransitiveClass.ordinal_iff idx).mpr γ.ordinal).toOrdinal
  have top : β.succ.val = (⟨γ.succ,OpenTuring.SetTheory.Classes.ordinal_in_class X γ.succ⟩ : ConstructiblePoint X) :=
    Subtype.ext (TransitiveClass.succ_val idx)
  have rank : C = cumulativeLevel β.succ.val := by
    rw [top]
    exact Subtype.ext (w.carrier.trans (TransitiveClass.cumulativeLevel_val γ.succ
      (Eq.mp (congrArg (RelativeConstructible X) w.carrier) C.property) (OpenTuring.SetTheory.Classes.ordinal_in_class X) γ.succ le_rfl).symm)
  obtain ⟨δ,equal⟩ := (successorRank_iff D).mp ((one successorRank).mp ((successorRank_iff C).mpr ⟨β,rank⟩))
  let θ := ((TransitiveClass.ordinal_iff δ.val).mp δ.ordinal).toOrdinal
  have θtop : δ.succ.val = (⟨θ.succ,OpenTuring.SetTheory.Classes.ordinal_in_class Y θ.succ⟩ : ConstructiblePoint Y) :=
    Subtype.ext (TransitiveClass.succ_val δ.val)
  have bound : (cumulativeLevel (⟨θ.succ,OpenTuring.SetTheory.Classes.ordinal_in_class Y θ.succ⟩ : ConstructiblePoint Y)).val = Y :=
    θtop ▸ congrArg Subtype.val equal.symm
  have defined : ℒₛₑₜ-relation[V] (DiagonalAt X history) := by
    let _ := (diagonalAt_defines (V := V)).to_definable
    definability
  have edge (a b : ConstructiblePoint X) (ab : MapAt X U a.val b.val) :
      DiagonalAt X history (f a).val (f b).val :=
    ⟨0,zero_mem_ω,a.val,b.val,(legs a _).mpr rfl,by simpa only [start,kpair.π₁_kpair] using ab,(legs b _).mpr rfl⟩
  have fixes : j D = D := Subtype.ext ((reads D _).mp (image ▸ edge C C w.fixesCarrier)).symm
  apply rank_extension_of_class_map J θ bound defined reads fixes
  let c : ConstructiblePoint X := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
  have inside : κ ∈ X := by
    rw [w.carrier]
    exact OpenTuring.SetTheory.Rank.cumulativeLevel_mono (le_of_lt γ.lt_succ) κ (w.lowerLevel ▸ w.moves_lower.1)
  have moved : w.classMap c ≠ c := by
    intro e
    have atC := w.classMap_at c
    rw [e] at atC
    exact w.movesCritical atC
  have mem := elementary (.mem 0 1 : Formula 2) ![c,C]
  change κ ∈ X ↔ (f c).val ∈ (f C).val at mem
  have target : (f c).val ∈ D.val := by rw [← image]; exact mem.mp inside
  refine ⟨f c,target,fun same => moved ?_⟩
  have agrees := (reads (f c) _).mp (edge c (w.classMap c) (w.classMap_at c))
  have eq := elementary (.eq 0 1 : Formula 2) ![w.classMap c,c]
  change w.classMap c = c ↔ f (w.classMap c) = f c at eq
  exact eq.mpr (Subtype.ext (agrees.trans (congrArg Subtype.val same)))

end OpenTuring.Theory.I0.Iteration
