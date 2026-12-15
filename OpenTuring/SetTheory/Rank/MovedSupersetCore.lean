module
public import OpenTuring.SetTheory.Rank.FoundationSemantics
public import OpenTuring.SetTheory.Rank.OrdinalCases

/-! Local rank facts used by the two interfaces to rank self-maps. -/
@[expose] public section

namespace OpenTuring.SetTheory.Rank

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Deleting a single member from a successor-closed rank does not lower it
into that rank. -/
theorem level_delete_not_mem_of_succClosed (γ : Ordinal V) (closed : SuccClosed γ)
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
  have marker := OpenTuring.SetTheory.Rank.level_in_level γ (β := (high.succ : V)) (closed high below)
  exact mem_irrefl _ (covers _ marker)

/-- A nonidentity self-map of a powerset domain moves a member of its base,
provided it reflects membership on the domain. -/
theorem exists_moved_in_power_base {D R : V}
    (transitive : IsTransitive D) (power : D = ℘ R)
    (f : {x : V // x ∈ D} → {x : V // x ∈ D})
    (memIff : ∀ a b, a.val ∈ b.val ↔ (f a).val ∈ (f b).val)
    (moved : ∃ p, f p ≠ p) : ∃ x, x.val ∈ R ∧ f x ≠ x := by
  classical
  by_contra none
  obtain ⟨p, moves⟩ := moved
  have fixed (x : {x : V // x ∈ D}) (inside : x.val ∈ R) : f x = x := by
    by_contra changes
    exact none ⟨x, inside, changes⟩
  apply moves
  apply Subtype.ext
  apply mem_ext_iff.mpr
  intro x
  have reflects (inside : x ∈ R) : x ∈ p.val ↔ x ∈ (f p).val := by
    have RIn : R ∈ D := power.symm ▸ self_mem_power R
    let a : {x : V // x ∈ D} := ⟨x, transitive.transitive R RIn x inside⟩
    have preservation := memIff a p
    rw [fixed a inside] at preservation
    exact preservation
  exact ⟨fun hx => (reflects (mem_power_iff.mp (power ▸ (f p).property) x hx)).mpr hx,
    fun hx => (reflects (mem_power_iff.mp (power ▸ p.property) x hx)).mp hx⟩

/-- A nonidentity map on the double-successor rank has a moved point
containing the base rank. Only membership reflection, a fixed predecessor
and preservation of represented unions of powersets, deletions and insertions
are used. The caller supplies these facts from its own representation of the map. -/
theorem exists_moved_superset_of_local_rank_map (γ : Ordinal V) :
    let D := cumulativeLevel (γ.succ.succ : V)
    let R := cumulativeLevel (γ.succ : V)
    let W := cumulativeLevel (γ : V)
    ∀ (f : {x : V // x ∈ D} → {x : V // x ∈ D}) (rIn : R ∈ D),
      f ⟨R, rIn⟩ = ⟨R, rIn⟩ →
      (∀ a b, a.val ∈ b.val ↔ (f a).val ∈ (f b).val) →
      (∀ out A, A.val = ℘ out.val → f A = A → f out = out) →
      (∀ out A x, out.val = A.val \ {x.val} → (f out).val = (f A).val \ {(f x).val}) →
      (∀ out A x, out.val = insert x.val A.val → (f out).val = insert (f x).val (f A).val) →
      (∃ p, f p ≠ p) → ∃ p, f p ≠ p ∧ W ⊆ p.val := by
  classical
  intro D R W f rIn rFixed memIff fixesPowerBase preservesDelete preservesInsert moves
  have DPower : D = ℘ R := level_succ γ.succ
  have RPower : R = ℘ W := level_succ γ
  have transitive : IsTransitive D := level_transitive γ.succ.succ
  let Rpoint : {x : V // x ∈ D} := ⟨R, rIn⟩
  have wIn : W ∈ R := RPower.symm ▸ self_mem_power W
  let Wpoint : {x : V // x ∈ D} := ⟨W, transitive.transitive R rIn W wIn⟩
  have Wfixed : f Wpoint = Wpoint := fixesPowerBase Wpoint Rpoint RPower rFixed
  obtain ⟨x, xR, xMoves⟩ := exists_moved_in_power_base transitive DPower f memIff moves
  have liftMoved : ∃ y, y.val ∈ R ∧ y.val ∉ W ∧ f y ≠ y := by
    by_cases xBelow : x.val ∈ W
    · let deleted : V := W \ {x.val}
      have deletedR : deleted ∈ R :=
        RPower.symm ▸ mem_power_iff.mpr (fun z hz => (mem_sdiff_iff.mp hz).1)
      let y : {x : V // x ∈ D} := ⟨deleted, transitive.transitive R rIn _ deletedR⟩
      have outside : deleted ∉ W := by
        rcases succ_or_closed γ with ⟨η, top⟩ | closed
        · let F := cumulativeLevel (η : V)
          have power : W = ℘ F := by simpa only [W, top] using level_succ η
          have FIn : F ∈ W := power.symm ▸ self_mem_power F
          let marker : {x : V // x ∈ D} := ⟨F, transitive.transitive W Wpoint.property F FIn⟩
          have markerFixed : f marker = marker := fixesPowerBase marker Wpoint power Wfixed
          have distinct : F ≠ x.val := fun same => xMoves ((Subtype.ext same : marker = x) ▸ markerFixed)
          have included : F ∈ deleted := mem_sdiff_iff.mpr ⟨FIn,
            fun hi => distinct (mem_singleton_iff.mp hi)⟩
          intro contradiction
          exact mem_irrefl F ((mem_power_iff.mp (power ▸ contradiction)) F included)
        · exact level_delete_not_mem_of_succClosed γ closed xBelow
      refine ⟨y, deletedR, outside, fun fixed => ?_⟩
      have relative := preservesDelete y Wpoint x rfl
      rw [Wfixed, fixed] at relative
      have member : (f x).val ∈ W := by
        simpa only [Wfixed] using (memIff x Wpoint).mp xBelow
      have equal : (f x).val = x.val := by
        by_contra differs
        have inside : (f x).val ∈ deleted := mem_sdiff_iff.mpr
          ⟨member, fun he => differs (mem_singleton_iff.mp he)⟩
        change deleted = W \ {(f x).val} at relative
        rw [relative] at inside
        exact (mem_sdiff_iff.mp inside).2 (mem_singleton_iff.mpr rfl)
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
  let parent : {x : V // x ∈ D} := ⟨insert y.val W, parentIn⟩
  refine ⟨parent, ?_, fun _ hz => mem_insert.mpr (.inr hz)⟩
  intro fixed
  have preserved := preservesInsert parent Wpoint y rfl
  rw [fixed, Wfixed] at preserved
  have image : (f y).val ∈ parent.val := preserved.symm ▸ mem_insert.mpr (.inl rfl)
  have staysOut : (f y).val ∉ W := by
    intro inside
    apply outside
    apply (memIff y Wpoint).mpr
    simpa only [Wfixed] using inside
  exact yMoves (Subtype.ext ((mem_insert.mp image).resolve_right staysOut))

end OpenTuring.SetTheory.Rank
