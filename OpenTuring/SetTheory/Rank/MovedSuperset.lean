module
public import OpenTuring.SetTheory.Rank.FoundationRankMap
public import OpenTuring.SetTheory.Rank.OrdinalCases

/-! Moved subsets near the top of a double-successor rank. -/
public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation
namespace OpenTuring.SetTheory.Rank
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_mem {D : V} (a b : StagePoint D) :
    (“a b. a ∈ b” : SetTheorySemisentence 2).Evalb ![a,b] ↔ a.val ∈ b.val := by
  simp
  rfl

private def updateFormula (remove : Bool) : SetTheorySemisentence 3 :=
  if remove then “out A x. ∀ z, z ∈ out ↔ (z ∈ A ∧ z ≠ x)”
  else “out A x. ∀ z, z ∈ out ↔ (z = x ∨ z ∈ A)”

private theorem eval_update {D : V} (trans : IsTransitive D) (remove : Bool) (out A x : StagePoint D) :
    (updateFormula remove).Evalb ![out,A,x] ↔
      out.val = if remove then A.val \ {x.val} else insert x.val A.val := by
  classical
  have convert (P : V → Prop) (inside : ∀ z, P z → z ∈ D) :
      (∀ z ∈ D, z ∈ out.val ↔ P z) ↔ (∀ z, z ∈ out.val ↔ P z) :=
    ⟨fun law z => ⟨fun hz => (law z (trans.transitive _ out.property z hz)).mp hz,
      fun hz => (law z (inside z hz)).mpr hz⟩, fun law z _ => law z⟩
  cases remove
  · rw [mem_ext_iff (x := out.val)]
    simp [updateFormula, ← Semiformula.Evalb.eq_1, mem_insert, Subtype.ext_iff]
    change (∀ z ∈ D, z ∈ out.val ↔ z = x.val ∨ z ∈ A.val) ↔ _
    exact convert _ (fun z hz => hz.elim (fun eq => eq.symm ▸ x.property)
      (trans.transitive _ A.property z))
  · rw [mem_ext_iff (x := out.val)]
    simp [updateFormula, ← Semiformula.Evalb.eq_1, mem_sdiff_iff, Subtype.ext_iff]
    change (∀ z ∈ D, z ∈ out.val ↔ z ∈ A.val ∧ z ≠ x.val) ↔ _
    exact convert _ (fun z hz => trans.transitive _ A.property z hz.1)

private theorem preserves_mem {D g : V} (fn : g ∈ D ^ D) (preserves : PreservesSatisfaction D D g)
    (a b : StagePoint D) :
    a.val ∈ b.val ↔ (graphMap fn a).val ∈ (graphMap fn b).val := by
  let f := graphMap fn
  have shape : f ∘ (![a,b] : Fin 2 → StagePoint D) = ![f a, f b] := by
    funext i
    have inside : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases inside i with rfl | rfl <;> rfl
  have law := graphMap_elementary fn preserves (“a b. a ∈ b” : SetTheorySemisentence 2) ![a,b]
  rw [show graphMap fn ∘ (![a,b] : Fin 2 → StagePoint D) = _ from shape] at law
  exact (eval_mem a b).symm.trans (law.trans (eval_mem (f a) (f b)))

private theorem preserves_update {D g : V} (fn : g ∈ D ^ D) (preserves : PreservesSatisfaction D D g)
    (trans : IsTransitive D) (remove : Bool) (out A x : StagePoint D)
    (shape : out.val = if remove then A.val \ {x.val} else insert x.val A.val) :
    (graphMap fn out).val = if remove then (graphMap fn A).val \ {(graphMap fn x).val}
      else insert (graphMap fn x).val (graphMap fn A).val := by
  let f := graphMap fn
  have env : f ∘ (![out,A,x] : Fin 3 → StagePoint D) = ![f out,f A,f x] := by
    funext i
    have inside : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases inside i with rfl | rfl | rfl <;> rfl
  have law := graphMap_elementary fn preserves (updateFormula remove) ![out,A,x]
  rw [show graphMap fn ∘ (![out,A,x] : Fin 3 → StagePoint D) = _ from env] at law
  exact (eval_update trans remove (f out) (f A) (f x)).mp
    (law.mp ((eval_update trans remove out A x).mpr shape))

private theorem moves_below_power {D g R : V} (fn : g ∈ D ^ D)
    (preserves : PreservesSatisfaction D D g) (trans : IsTransitive D) (shape : D = ℘ R)
    (moved : ∃ p ∈ D, ⟨p,p⟩ₖ ∉ g) :
    ∃ x : StagePoint D, x.val ∈ R ∧ graphMap fn x ≠ x := by
  classical
  let f := graphMap fn
  by_contra none
  obtain ⟨p, pd, moves⟩ := moved
  let pt : StagePoint D := ⟨p, pd⟩
  have fixed (x : StagePoint D) (inside : x.val ∈ R) : f x = x := by
    by_contra changes
    exact none ⟨x, inside, changes⟩
  apply moves
  apply (graphMap_entry_iff fn pt pt).mpr
  apply Subtype.ext
  apply mem_ext_iff.mpr
  intro x
  have reflects (inside : x ∈ R) : x ∈ p ↔ x ∈ (f pt).val := by
    let a : StagePoint D := ⟨x, trans.transitive R (shape.symm ▸ self_mem_power R) x inside⟩
    have h := preserves_mem fn preserves a pt
    change a.val ∈ pt.val ↔ (f a).val ∈ (f pt).val at h
    rw [fixed a inside] at h
    exact h
  exact ⟨fun hx => (reflects ((mem_power_iff.mp (shape ▸ pd)) x hx)).mp hx,
    fun hx => (reflects ((mem_power_iff.mp (shape ▸ (f pt).property)) x hx)).mpr hx⟩

private theorem complement_at_limit (γ : Ordinal V) (closed : SuccClosed γ)
    {x : V} (inside : x ∈ cumulativeLevel (γ : V)) :
    cumulativeLevel (γ : V) \ {x} ∉ cumulativeLevel (γ : V) := by
  intro complement
  obtain ⟨a, aBelow, atA⟩ := (mem_cumulativeLevel γ).mp inside
  obtain ⟨b, bBelow, atB⟩ := (mem_cumulativeLevel γ).mp complement
  let α : Ordinal V := (IsOrdinal.of_mem aBelow).toOrdinal
  let β : Ordinal V := (IsOrdinal.of_mem bBelow).toOrdinal
  let high := max α β
  have below : high < γ := max_lt_iff.mpr ⟨aBelow, bBelow⟩
  have xIn : x ∈ cumulativeLevel (high.succ : V) := by
    rw [OpenTuring.SetTheory.Rank.level_succ, mem_power_iff]
    exact subset_trans atA (cumulativeLevel_mono (le_max_left α β))
  have covers : cumulativeLevel (γ : V) ⊆ cumulativeLevel (high.succ : V) := by
    intro w hw
    by_cases same : w = x
    · exact same.symm ▸ xIn
    · have present : w ∈ cumulativeLevel (γ : V) \ {x} := mem_sdiff_iff.mpr
        ⟨hw, fun h => same (mem_singleton_iff.mp h)⟩
      exact cumulativeLevel_mono (le_trans (le_max_right α β) (le_of_lt high.lt_succ)) _ (atB w present)
  have marker := (mem_cumulativeLevel γ).mpr ⟨high.succ, closed high below, subset_refl _⟩
  exact mem_irrefl _ (covers _ marker)

/-- Every nontrivial elementary map at a double-successor level has a
moved point containing the level at the base ordinal. -/
theorem exists_moved_superset_of_rank_embedding (γ : Ordinal V) {g : V}
    (fn : g ∈ cumulativeLevel (γ.succ.succ : V) ^ cumulativeLevel (γ.succ.succ : V))
    (preserves : PreservesSatisfaction (cumulativeLevel (γ.succ.succ : V))
      (cumulativeLevel (γ.succ.succ : V)) g)
    (moves : ∃ p ∈ cumulativeLevel (γ.succ.succ : V), ⟨p, p⟩ₖ ∉ g) :
    ∃ p ∈ cumulativeLevel (γ.succ.succ : V), ⟨p,p⟩ₖ ∉ g ∧
      cumulativeLevel (γ : V) ⊆ p := by
  classical
  let D := cumulativeLevel (γ.succ.succ : V)
  let R := cumulativeLevel (γ.succ : V)
  let W := cumulativeLevel (γ : V)
  have DPower : D = ℘ R := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have RPower : R = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  let f := graphMap fn
  let Rpoint : StagePoint D := ⟨R, DPower.symm ▸ self_mem_power R⟩
  have Rfixed : f Rpoint = Rpoint := graphMap_fixes_previous_level γ fn preserves Rpoint.property
  have wIn : W ∈ R := by rw [RPower]; exact self_mem_power W
  let Wpoint : StagePoint D := ⟨W, transitive.transitive R Rpoint.property W wIn⟩
  have WUnion : W = ⋃ˢ R := by rw [RPower, union_powerset]
  have Wfixed : f Wpoint = Wpoint :=
    graphMap_fixes_union transitive fn preserves Wpoint Rpoint WUnion Rfixed
  obtain ⟨x, xR, xMoves⟩ := moves_below_power fn preserves transitive DPower moves
  have liftMoved : ∃ y : StagePoint D, y.val ∈ R ∧ y.val ∉ W ∧ f y ≠ y := by
    by_cases xBelow : x.val ∈ W
    · let deleted : V := W \ {x.val}
      have sub : deleted ⊆ W := fun z hz => (mem_sdiff_iff.mp hz).1
      have deletedR : deleted ∈ R := RPower.symm ▸ mem_power_iff.mpr sub
      let y : StagePoint D := ⟨deleted, transitive.transitive _ Rpoint.property _ deletedR⟩
      have outside : deleted ∉ W := by
        rcases succ_or_closed γ with ⟨η, top⟩ | closed
        · let F := cumulativeLevel (η : V)
          have power : W = ℘ F := by simpa only [W, top] using OpenTuring.SetTheory.Rank.level_succ η
          have FIn : F ∈ W := power.symm ▸ self_mem_power F
          let marker : StagePoint D := ⟨F, transitive.transitive _ Wpoint.property _ FIn⟩
          have markerUnion : F = ⋃ˢ W := by rw [power, union_powerset]
          have markerFixed : f marker = marker :=
            graphMap_fixes_union transitive fn preserves marker Wpoint markerUnion Wfixed
          have distinct : F ≠ x.val := fun same => xMoves ((Subtype.ext same : marker = x) ▸ markerFixed)
          have included : F ∈ deleted := mem_sdiff_iff.mpr ⟨FIn,
            fun hi => distinct (mem_singleton_iff.mp hi)⟩
          intro contradiction
          exact mem_irrefl F ((mem_power_iff.mp (power ▸ contradiction)) F included)
        · exact complement_at_limit γ closed xBelow
      refine ⟨y, deletedR, outside, fun fixed => ?_⟩
      have relative := preserves_update fn preserves transitive true y Wpoint x rfl
      change (f y).val = (f Wpoint).val \ {(f x).val} at relative
      rw [Wfixed, fixed] at relative
      have member : (f x).val ∈ W := by
        have edge := (preserves_mem fn preserves x Wpoint).mp xBelow
        change (f x).val ∈ (f Wpoint).val at edge
        simpa only [Wfixed] using edge
      have equal : (f x).val = x.val := by
        by_contra differs
        have inside : (f x).val ∈ deleted := mem_sdiff_iff.mpr ⟨member, fun he => differs (mem_singleton_iff.mp he)⟩
        change deleted = W \ {(f x).val} at relative
        rw [relative] at inside
        have impossible := mem_sdiff_iff.mp inside
        exact impossible.2 (mem_singleton_iff.mpr rfl)
      exact xMoves (Subtype.ext equal)
    · exact ⟨x, xR, xBelow, xMoves⟩
  obtain ⟨y, yR, outside, yMoves⟩ := liftMoved
  have subR : W ⊆ R := cumulativeLevel_mono (le_of_lt γ.lt_succ)
  have contains : insert y.val W ⊆ R := by
    intro z hz
    rcases mem_insert.mp hz with rfl | member
    · exact yR
    · exact subR z member
  have parentIn : insert y.val W ∈ D :=
    (congrArg (fun S : V => insert y.val W ∈ S) DPower).mpr (mem_power_iff.mpr contains)
  let parent : StagePoint D := ⟨insert y.val W, parentIn⟩
  refine ⟨parent.val, parent.property, ?_, ?_⟩
  · intro loop
    have fixed : f parent = parent := ((graphMap_entry_iff fn parent parent).mp loop).symm
    have preserved := preserves_update fn preserves transitive false parent Wpoint y rfl
    change (f parent).val = insert (f y).val (f Wpoint).val at preserved
    rw [fixed, Wfixed] at preserved
    have image : (f y).val ∈ parent.val := preserved.symm ▸ mem_insert.mpr (.inl rfl)
    have staysOut : (f y).val ∉ W := by
      intro inside
      apply outside
      apply (preserves_mem fn preserves y Wpoint).mpr
      change (f y).val ∈ (f Wpoint).val
      simpa only [Wfixed] using inside
    exact yMoves (Subtype.ext ((mem_insert.mp image).resolve_right staysOut))
  · exact fun _ hz => mem_insert.mpr (.inr hz)

end OpenTuring.SetTheory.Rank
